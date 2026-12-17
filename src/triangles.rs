// Separate exhaustive check of the minimum complete no-three-in-line set.
// Compile with rustc --edition=2021 -C opt-level=3 -C target-cpu=native triangles.rs
// No external crates. Indices used internally run from 0 to n*n - 1.
#![forbid(unsafe_code)]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
const MAX: usize = 12;
const BLOCKS: usize = 512;
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Set([u64; 4]);

impl Set {
    fn point(i: usize) -> Self {
        let mut z = Self::default();
        z.0[i / 64] = 1 << (i % 64);
        z
    }
    fn has(self, i: usize) -> bool {
        (self.0[i / 64] >> (i % 64)) & 1 == 1
    }
    fn union(self, b: Self) -> Self {
        Set([
            self.0[0] | b.0[0],
            self.0[1] | b.0[1],
            self.0[2] | b.0[2],
            self.0[3] | b.0[3],
        ])
    }
    fn minus(self, b: Self) -> Self {
        Set([
            self.0[0] & !b.0[0],
            self.0[1] & !b.0[1],
            self.0[2] & !b.0[2],
            self.0[3] & !b.0[3],
        ])
    }
    fn count(self) -> i32 {
        self.0.iter().map(|word| word.count_ones() as i32).sum()
    }
}

struct Board {
    n: usize,
    k: usize,
    census: Option<usize>, // maximum open sites allowed at exactly k dots
    all: Set,
    key: Vec<i32>,
    lines: Vec<Vec<Set>>,
    triples: Vec<[usize; 3]>,
}

fn gcd(a: i32, b: i32) -> i32 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

impl Board {
    fn new(n: usize, k: usize, census: Option<usize>) -> Self {
        let size = n * n;
        let mut lines = vec![vec![Set::default(); size]; size];
        let mut images = vec![[0; 8]; size];
        let mut all = Set::default();
        let mut key = Vec::new();
        let max = n as i32 - 1;
        let inside = |x: i32, y: i32| x >= 0 && x <= max && y >= 0 && y <= max;
        let mut used = vec![vec![false; size]; size];
        for p in 0..size {
            all = all.union(Set::point(p));
            let (x, y) = ((p % n) as i32, (p / n) as i32);
            // Prefer deleting a dot near the center when losses tie.
            key.push((2 * x - max).pow(2) + (2 * y - max).pow(2));
            let (u, v) = (max - x, max - y);
            for (i, (a, b)) in [
                (x, y),
                (y, u),
                (u, v),
                (v, x),
                (x, v),
                (v, u),
                (u, y),
                (y, x),
            ]
            .into_iter()
            .enumerate()
            {
                images[p][i] = a as usize + n * b as usize;
            }
            // Walk each full geometric line once, from its first lattice site.
            for dy in 0..=max {
                for dx in -max..=max {
                    if dy == 0 && dx <= 0 || gcd(dx.abs(), dy) != 1 || inside(x - dx, y - dy) {
                        continue;
                    }
                    let mut points = Vec::new();
                    let mut line = Set::default();
                    let (mut a, mut b) = (x, y);
                    while inside(a, b) {
                        let z = (a + b * n as i32) as usize;
                        line = line.union(Set::point(z));
                        points.push(z);
                        a += dx;
                        b += dy;
                    }
                    for &i in &points {
                        for &j in &points {
                            if i != j {
                                assert!(!used[i][j]);
                                used[i][j] = true;
                                lines[i][j] = line.minus(Set::point(i)).minus(Set::point(j));
                            }
                        }
                    }
                }
            }
        }
        for a in 0..size {
            for b in 0..size {
                assert_eq!(used[a][b], a != b);
            }
        }
        let mut triples = Vec::new();
        for a in 0..size {
            for b in a + 1..size {
                'third: for c in b + 1..size {
                    if lines[a][b].has(c) {
                        continue;
                    }
                    for j in 1..8 {
                        let mut image = [images[a][j], images[b][j], images[c][j]];
                        image.sort_unstable();
                        if image < [a, b, c] {
                            continue 'third;
                        }
                    }
                    triples.push([a, b, c]);
                }
            }
        }
        Self {
            n,
            k,
            census,
            all,
            key,
            lines,
            triples,
        }
    }
}

// A projection onto the r cheapest old dots, plus all later additions.
// For every r >= 2 let D be their total current loss. The next gain g
// satisfies (r-1)g <= D. After the step their loss plus that of the
// new dot is at most D+2g. Use the closed-form bound for the remaining
// steps as well. All numbers in this function fit signed 32-bit integers.
fn range(losses: &mut [i32], left: usize, missing: i32) -> (i32, i32) {
    losses.sort_unstable();
    let (mut lo, mut hi) = (0, 196);
    let mut sum = losses[0];
    for (i, &v) in losses.iter().enumerate().skip(1) {
        sum += v;
        let r = i as i32 + 1;
        let q = r + left as i32;
        let last = q * (q - 1);
        let next = (r + 1) * r;
        hi = hi.min(sum / (r - 1));
        let need = 2 * next * missing - (last - next) * sum;
        lo = lo.max((need + 2 * last - 1) / (2 * last));
    }
    (lo, hi)
}

#[derive(Default)]
struct Path {
    dots: [usize; MAX],
    solutions: Vec<Vec<usize>>,
    visits: [u64; MAX + 1],
}
impl Path {
    fn start(&mut self, b: &Board, tri: [usize; 3]) -> Option<Vec<usize>> {
        let [x, y, z] = tri;
        self.dots[..3].copy_from_slice(&tri);
        let mut minus = [Set::default(); MAX];
        minus[0] = b.lines[y][z];
        minus[1] = b.lines[x][z];
        minus[2] = b.lines[x][y];
        let covered = minus[0].union(minus[1]).union(minus[2]);
        let free = b
            .all
            .minus(covered)
            .minus(Set::point(x))
            .minus(Set::point(y))
            .minus(Set::point(z));
        let mut costs = [0; MAX];
        for j in 0..3 {
            costs[j] = covered.minus(minus[j]).count();
        }
        self.extend(b, 3, covered, free, &minus, &mut costs)
    }

    fn extend(
        &mut self,
        b: &Board,
        s: usize,
        covered: Set,
        free: Set,
        minus: &[Set; MAX],
        costs: &mut [i32; MAX],
    ) -> Option<Vec<usize>> {
        self.visits[s] += 1;
        let open = free.count();
        let allowance = b.census.unwrap_or(0) as i32;
        if open == 0 || (s == b.k && open <= allowance) {
            let result = self.dots[..s].to_vec();
            if b.census.is_some() {
                self.solutions.push(result);
                return None;
            }
            return Some(result);
        }
        if s == b.k {
            return None;
        }
        let missing = open - (b.k - s) as i32 - allowance;
        let (lo, hi) = range(&mut costs[..s], b.k - s, missing);
        if lo > hi {
            return None;
        }
        let mut removed = [Set::default(); MAX];
        let mut losses = [0; MAX];
        for (j, word) in free.0.iter().enumerate() {
            let mut todo = *word;
            'candidate: while todo != 0 {
                let x = j * 64 + todo.trailing_zeros() as usize;
                todo &= todo - 1;
                let row = &b.lines[x];
                let mut added = Set::default();
                for &y in &self.dots[..s] {
                    added = added.union(row[y]);
                }
                let g = added.minus(covered).count();
                if g < lo || g > hi {
                    continue;
                }
                let new = covered.union(added);
                // New lines through x have no site in common after excluding x.
                // Recompute the blocked sites with each dot absent in turn.
                for i in (0..s).rev() {
                    let y = self.dots[i];
                    let old_without = minus[i].union(added.minus(row[y]));
                    let loss = new.minus(old_without).count();
                    if (loss, b.key[y]) < (g, b.key[x]) {
                        continue 'candidate;
                    }
                    removed[i] = old_without;
                    losses[i] = loss;
                }
                removed[s] = covered;
                losses[s] = g;
                self.dots[s] = x;
                let next = free.minus(added).minus(Set::point(x));
                if let Some(w) = self.extend(b, s + 1, new, next, &removed, &mut losses) {
                    return Some(w);
                }
            }
        }
        None
    }
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let census = if args.len() >= 5 && args[args.len() - 2] == "--census" {
        let holes = args.pop().unwrap().parse::<usize>().unwrap();
        args.pop();
        Some(holes)
    } else {
        None
    };
    let a: Vec<usize> = args.iter().map(|s| s.parse().unwrap()).collect();
    assert!(
        a.len() == 3 || a.len() == 5,
        "usage: triangles SIDE BUDGET THREADS [FIRST_BLOCK END_BLOCK] [--census HOLES]"
    );
    let (n, k, threads) = (a[0], a[1], a[2]);
    assert!((2..=14).contains(&n) && (3..=MAX).contains(&k) && threads >= 1);
    let (start, end) = if a.len() == 3 {
        (0, BLOCKS)
    } else {
        (a[3], a[4])
    };
    assert!(start < end && end <= BLOCKS);
    assert!(census.unwrap_or(0) <= n * n);
    let b = Board::new(n, k, census);
    eprintln!(
        "{} x {}, at most {}, {} triangle representatives",
        b.n,
        b.n,
        k,
        b.triples.len()
    );
    let next = AtomicUsize::new(start);
    let hits = AtomicUsize::new(0);
    thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| loop {
                let block = next.fetch_add(1, Ordering::Relaxed);
                if block >= end {
                    break;
                }
                let mut path = Path::default();
                for j in (block..b.triples.len()).step_by(BLOCKS) {
                    if let Some(w) = path.start(&b, b.triples[j]) {
                        hits.fetch_add(1, Ordering::Relaxed);
                        let coords: Vec<_> = w
                            .iter()
                            .map(|v| format!("{},{}", v % n + 1, v / n + 1))
                            .collect();
                        println!("witness {}", coords.join(" "));
                        return;
                    }
                }
                let fields: Vec<_> = path.visits[3..=k].iter().map(|v| v.to_string()).collect();
                for p in &path.solutions {
                    let sites: Vec<String> = p.iter().map(|i| i.to_string()).collect();
                    println!("hit,{block},{}", sites.join(","));
                }
                if census.is_some() {
                    println!("{},{},{}", block, fields.join(","), path.solutions.len());
                } else {
                    println!("{},{}", block, fields.join(","));
                }
            });
        }
    });
    if hits.load(Ordering::Relaxed) > 0 {
        std::process::exit(1);
    }
    eprintln!("blocks [{start},{end}) exhausted");
}
