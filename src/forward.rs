// Second implementation of the pair search for the threshold theorem.
// Lines start at their first lattice point. We store coverage after
// deleting each dot, and round gains forward to test an extension.
// The starting pairs and counts at every depth should match threshold.cpp.
#![forbid(unsafe_code)]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

const LIMIT: usize = 11;

#[derive(Clone, Copy)]
struct Mask<const W: usize>([u64; W]);

impl<const W: usize> Mask<W> {
    fn empty() -> Self {
        Self([0; W])
    }
    fn mark(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }
    fn unmark(&mut self, i: usize) {
        self.0[i / 64] &= !(1 << (i % 64));
    }
    fn with(mut self, b: Self) -> Self {
        for i in 0..W {
            self.0[i] |= b.0[i];
        }
        self
    }
    fn less(mut self, b: Self) -> Self {
        for i in 0..W {
            self.0[i] &= !b.0[i];
        }
        self
    }
    fn both(mut self, b: Self) -> Self {
        for i in 0..W {
            self.0[i] &= b.0[i];
        }
        self
    }
    fn count(&self) -> usize {
        self.0.iter().map(|v| v.count_ones() as usize).sum()
    }
}

fn gcd(x: i32, y: i32) -> i32 {
    if y == 0 {
        x
    } else {
        gcd(y, x % y)
    }
}

struct Data<const W: usize> {
    n: usize,
    k: usize,
    all: Mask<W>,
    key: Vec<usize>,
    line: Vec<Vec<Mask<W>>>,
    possible: Vec<Vec<Mask<W>>>,
    roots: Vec<(usize, usize)>,
    // Extra coverage possible in t more steps with a tracked group
    // of r dots and a current cost sum bounded by w.
    future: Vec<Vec<Vec<usize>>>,
}
fn forecast(t: usize, r: usize, mut w: usize) -> usize {
    let mut total = 0;
    for d in r - 1..r - 1 + t {
        let gain = w / d;
        w += gain * 2;
        total += gain;
    }
    total
}
impl<const W: usize> Data<W> {
    fn new(n: usize, k: usize) -> Self {
        let size = n * n;
        assert!(size <= 64 * W);
        let mut line = vec![vec![Mask::empty(); size]; size];
        let mut possible = vec![vec![Mask::empty(); n]; size];
        let mut built = vec![vec![false; size]; size];
        let mut image = vec![[0; 8]; size];
        let mut key = Vec::new();
        let mut all = Mask::empty();
        let side = n as i32;
        let inside = |x: i32, y: i32| x >= 0 && x < side && y >= 0 && y < side;
        for z in 0..size {
            all.mark(z);
            let (a, b) = ((z % n) as i32, (z / n) as i32);
            for i in 0..8 {
                let (mut x, mut y) = (a, b);
                if i >= 4 {
                    x = side - 1 - x;
                }
                for _ in 0..i % 4 {
                    (x, y) = (side - 1 - y, x);
                }
                image[z][i] = (x + side * y) as usize;
            }
            key.push(*image[z].iter().min().unwrap());
            // Choose only primitive directions, with one of the two signs.
            for x in 0..side {
                for y in 1 - side..side {
                    if x == 0 && y < 0
                        || gcd(x, y.abs()) != 1
                        || inside(a - x, b - y)
                        || !inside(a + x, b + y)
                    {
                        continue;
                    }
                    let mut points = Vec::new();
                    let mut sites = Mask::empty();
                    let (mut u, mut v) = (a, b);
                    while inside(u, v) {
                        let p = (u + side * v) as usize;
                        points.push(p);
                        sites.mark(p);
                        u += x;
                        v += y;
                    }
                    // If an insertion needs d extra units of loss at p,
                    // the line needs at least d+2 sites. Its primitive
                    // step height must therefore be at most (n-1)/(d+1).
                    let max_extra = (n - 1) / (x.max(y.abs()) as usize) - 1;
                    for &p in &points {
                        for &q in &points {
                            if p == q {
                                continue;
                            }
                            assert!(!built[p][q]);
                            built[p][q] = true;
                            let mut rest = sites;
                            rest.unmark(p);
                            rest.unmark(q);
                            line[p][q] = rest;
                            for d in 1..=max_extra {
                                possible[p][d].mark(q);
                            }
                        }
                    }
                }
            }
        }
        let mut roots = Vec::new();
        for p in 0..size {
            for q in p + 1..size {
                assert!(built[p][q] && built[q][p]);
                let length = line[p][q].count();
                if length + forecast(k - 2, 2, 2 * length) < size - k {
                    continue;
                }
                let least = (0..8)
                    .map(|i| {
                        let (x, y) = (image[p][i], image[q][i]);
                        (x.min(y), x.max(y))
                    })
                    .min()
                    .unwrap();
                if least == (p, q) {
                    roots.push((p, q));
                }
            }
        }
        let mut future = vec![vec![Vec::new(); k + 1]; k];
        for t in 1..=k - 2 {
            for r in 2..=k - t {
                future[t][r] = (0..=2 * size).map(|w| forecast(t, r, w)).collect();
            }
        }
        Self {
            n,
            k,
            all,
            key,
            line,
            possible,
            roots,
            future,
        }
    }

    fn interval(&self, s: usize, open: usize, cost: &[usize]) -> Option<(usize, usize)> {
        let left = self.k - s;
        let deficit = open.saturating_sub(left);
        let mut low = if left == 1 { deficit } else { 0 };
        let mut high = open - 1;
        let mut sorted = [0; LIMIT];
        sorted[..s].copy_from_slice(cost);
        sorted[..s].sort_unstable();
        let mut w = sorted[0];
        for r in 2..=s {
            w += sorted[r - 1];
            high = high.min(w / (r - 1));
            if low > high {
                return None;
            }
            if left == 1 {
                continue;
            }
            // Find the first possible integer gain by trying the forward
            // bound. The real-valued version gives a starting estimate.
            let q = r + left;
            let a = q * (q - 1);
            let b = r * (r + 1);
            let v = (2 * b * deficit).saturating_sub((a - b) * w);
            low = low.max(v.div_ceil(2 * a));
            let table = &self.future[left - 1][r + 1];
            while low <= high && low + table[w + 2 * low] < deficit {
                low += 1;
            }
            if low > high {
                return None;
            }
        }
        Some((low, high))
    }
}
#[derive(Default)]
struct Path {
    dots: [usize; LIMIT],
    visits: [u64; LIMIT + 1],
}

impl Path {
    fn search<const W: usize>(&mut self, data: &Data<W>, start: usize) -> Option<Vec<usize>> {
        let (a, b) = data.roots[start];
        self.dots[0] = a;
        self.dots[1] = b;
        let blocked = data.line[a][b];
        let mut free = data.all.less(blocked);
        free.unmark(a);
        free.unmark(b);
        let h = blocked.count();
        self.visit(data, 2, blocked, free, &[Mask::empty(); LIMIT], &[h; LIMIT])
    }
    fn visit<const W: usize>(
        &mut self,
        data: &Data<W>,
        s: usize,
        blocked: Mask<W>,
        free: Mask<W>,
        absent: &[Mask<W>; LIMIT],
        cost: &[usize; LIMIT],
    ) -> Option<Vec<usize>> {
        self.visits[s] += 1;
        let open = free.count();
        if open == 0 {
            return Some(self.dots[..s].to_vec());
        }
        if s == data.k {
            return None;
        }
        let (low, high) = data.interval(s, open, &cost[..s])?;
        let mut pool = free;
        for j in 0..s {
            if cost[j] < low {
                let d = low - cost[j];
                if d > data.n - 2 {
                    return None;
                }
                pool = pool.both(data.possible[self.dots[j]][d]);
            }
        }
        let mut lost = [0; LIMIT];
        let mut without = [Mask::empty(); LIMIT];
        for j in 0..W {
            let mut choices = pool.0[j];
            'dot: while choices != 0 {
                let x = 64 * j + choices.trailing_zeros() as usize;
                choices &= choices - 1;
                let row = &data.line[x];
                let mut new = Mask::empty();
                for &p in &self.dots[..s] {
                    new = new.with(row[p]);
                }
                let gain = new.less(blocked).count();
                if gain < low || gain > high {
                    continue;
                }
                let covered = blocked.with(new);
                // Lines through x are disjoint outside x. Removing p
                // undoes just one of the lines that have been added.
                for i in (0..s).rev() {
                    let p = self.dots[i];
                    without[i] = absent[i].with(new.less(row[p]));
                    lost[i] = covered.less(without[i]).count();
                    if (lost[i], data.key[p]) < (gain, data.key[x]) {
                        continue 'dot;
                    }
                }
                without[s] = blocked;
                lost[s] = gain;
                self.dots[s] = x;
                let mut rest = free.less(new);
                rest.unmark(x);
                if let Some(found) = self.visit(data, s + 1, covered, rest, &without, &lost) {
                    return Some(found);
                }
            }
        }
        None
    }
}

fn run<const W: usize>(args: &[usize]) {
    let b = Data::<W>::new(args[0], args[1]);
    let (first, stop) = if args.len() == 5 {
        (args[3], args[4])
    } else {
        (0, b.roots.len())
    };
    assert!(first <= stop && stop <= b.roots.len());
    eprintln!(
        "{} x {} budget {} with {} pairs, [{first},{stop})",
        b.n,
        b.n,
        b.k,
        b.roots.len()
    );
    let case = AtomicUsize::new(first);
    let hits = AtomicUsize::new(0);
    thread::scope(|scope| {
        for _ in 0..args[2] {
            scope.spawn(|| loop {
                let id = case.fetch_add(1, Ordering::Relaxed);
                if id >= stop {
                    break;
                }
                let mut path = Path::default();
                let answer = path.search(&b, id);
                let (p, q) = b.roots[id];
                let visits = path.visits[2..=b.k]
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                let outcome = match answer {
                    Some(dots) => {
                        hits.fetch_add(1, Ordering::Relaxed);
                        format!(
                            "witness {}",
                            dots.iter()
                                .map(ToString::to_string)
                                .collect::<Vec<_>>()
                                .join(" ")
                        )
                    }
                    None => String::from("none"),
                };
                println!("{id},{p},{q},{visits},{outcome}");
            });
        }
    });
    if hits.load(Ordering::Relaxed) > 0 {
        std::process::exit(1);
    }
}
fn main() {
    let args: Vec<usize> = std::env::args()
        .skip(1)
        .map(|a| a.parse().unwrap())
        .collect();
    assert!(
        args.len() == 3 || args.len() == 5,
        "forward SIDE BUDGET THREADS [FIRST END]"
    );
    let n = args[0];
    assert!(
        (2..=32).contains(&n) && (2..=LIMIT).contains(&args[1]) && args[1] <= n * n && args[2] > 0
    );
    match n {
        2..=16 => run::<4>(&args),
        17..=19 => run::<6>(&args),
        20..=22 => run::<8>(&args),
        23..=27 => run::<12>(&args),
        _ => run::<16>(&args),
    }
}
