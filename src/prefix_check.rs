// Independent verifier for a file of integer dots. Any ordering is accepted.
// It checks legality and completeness of all prefix squares using one bit per
// site, visiting the two new edges after each square has been assembled.
use std::env;
use std::fs;
type Point = (i32, i32);

fn gcd(mut a: i32, mut b: i32) -> i32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

struct Table {
    n: i32,
    bits: Vec<u64>,
}

impl Table {
    fn index(&self, (x, y): Point) -> usize {
        ((x - 1) * self.n + y - 1) as usize
    }
    fn has(&self, p: Point) -> bool {
        let i = self.index(p);
        self.bits[i / 64] & (1u64 << (i % 64)) != 0
    }
    fn set(&mut self, i: usize) {
        self.bits[i / 64] |= 1u64 << (i % 64);
    }
    // Number of steps in one direction before leaving [1,n].
    fn span(&self, x: i32, step: i32) -> i32 {
        if step > 0 {
            (self.n - x) / step
        } else if step < 0 {
            (x - 1) / (-step)
        } else {
            self.n
        }
    }
    fn line(&mut self, p: Point, q: Point) {
        let (dx, dy) = (p.0 - q.0, p.1 - q.1);
        let g = gcd(dx.abs(), dy.abs());
        let (a, b) = (dx / g, dy / g);
        let lo = -self.span(q.0, -a).min(self.span(q.1, -b));
        let hi = self.span(q.0, a).min(self.span(q.1, b));
        let stride = i64::from(a) * i64::from(self.n) + i64::from(b);
        let mut index = self.index(q) as i64 + i64::from(lo) * stride;
        for _ in lo..=hi {
            self.set(index as usize);
            index += stride;
        }
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert!(args.len() == 3, "Usage: prefix_check SIDE FILE");
    let n: i32 = args[1].parse().expect("Side must be an integer");
    assert!((1..=40_000).contains(&n));
    let mut points = Vec::new();
    for line in fs::read_to_string(&args[2])
        .expect("Need coordinates")
        .lines()
    {
        let mut values = line.split_whitespace().map(|v| v.parse::<i32>().unwrap());
        let p = (values.next().unwrap(), values.next().unwrap());
        assert!(values.next().is_none());
        assert!((1..=n).contains(&p.0) && (1..=n).contains(&p.1), "Out of bounds");
        points.push(p);
    }
    // Group by square, then sort by column and row inside each group.
    points.sort_unstable_by_key(|&(x, y)| (x.max(y), x, y));
    let mut table = Table {
        n,
        bits: vec![0; (n * n + 63) as usize / 64],
    };
    let mut k = 0;
    let mut record = (0usize, 1usize);
    for m in 1..=n {
        while k < points.len() && points[k].0.max(points[k].1) == m {
            let p = points[k];
            assert!(!table.has(p), "Repeated dot or collinear triple at {p:?}");
            table.set(table.index(p));
            for &q in &points[..k] {
                table.line(p, q);
            }
            k += 1;
        }
        for i in 1..=m {
            assert!(table.has((i, m)), "Unblocked site ({i},{m}) on side {m}");
            assert!(table.has((m, i)), "Unblocked site ({m},{i}) on side {m}");
        }
        if m >= 3 {
            assert!(20 * k <= 39 * m as usize, "Too many dots on side {m}");
            if k * record.1 > record.0 * (m as usize) {
                record = (k, m as usize);
            }
        }
        if m % 5000 == 0 {
            eprintln!("Checked through side {m} with {k} dots");
        }
    }
    assert_eq!(k, points.len());
    if n == 40_000 {
        assert!(k <= 57_500, "The bound for enlargement through 50,000 failed");
    }
    println!("Verified all squares through side {n}. Final count {k}.");
    if n >= 3 {
        println!(
            "Largest count / side from side 3 is {} / {}.",
            record.0, record.1
        );
    }
}
