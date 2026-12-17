CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra
ARCH ?= -march=native
OMP ?= -fopenmp
RUSTC ?= rustc
RUSTFLAGS ?= -C opt-level=3 -C target-cpu=native -C overflow-checks=on
export OMP_NUM_THREADS ?= 4
PYTHON ?= python3
PROGRAMS = bound ledger reference symmetry orbits
BINS = $(addprefix build/,$(PROGRAMS)) build/triangles
.PHONY: all test extended audit compare10 reference10 replay11 profile reproduce paper symmetric proof proof-square proof8 proof9 proof-large proof-doubling proof-shifted threshold forward square-sizes all-sides
all: $(BINS)

build:
	mkdir -p build

build/%: src/%.cpp | build
	$(CXX) $(CXXFLAGS) $(ARCH) $(OMP) $< -o $@

build/ledger build/bound: src/search.hpp

build/triangles build/forward build/prefix_check: build/%: src/%.rs | build
	cd src && $(RUSTC) --edition=2021 $(RUSTFLAGS) $*.rs -o ../$@

paper: | build
	$(PYTHON) tests/paper_checks.py
	$(PYTHON) tests/doubling.py
	$(PYTHON) tests/shifted.py
	$(PYTHON) tests/four_dots.py
	$(PYTHON) tests/five_geometry.py
	$(PYTHON) tests/six_geometry.py
	$(PYTHON) tests/height_checks.py
	$(PYTHON) tests/square_tables.py
	$(PYTHON) tools/full_square.py
	$(PYTHON) tools/five.py > build/five.txt
	diff -u results/five.txt build/five.txt
	$(PYTHON) tools/six.py > build/six.txt
	diff -u results/six.txt build/six.txt
	$(PYTHON) tools/heights.py > build/heights.txt
	diff -u results/heights.txt build/heights.txt

test: all paper build/threshold build/forward build/shells build/prefix_check
	$(PYTHON) tools/prime_cover.py
	$(PYTHON) tools/bounds_data.py --check
	$(PYTHON) tests/prefixes.py
	$(PYTHON) tests/threshold.py
	$(PYTHON) tools/square_sizes.py
	$(PYTHON) tests/side36.py
	$(PYTHON) tests/large_grids.py
	$(PYTHON) tools/board_data.py --check
	$(PYTHON) tests/small_boards.py
	$(PYTHON) tests/check.py
	$(PYTHON) tests/triangle_controls.py
	$(PYTHON) tests/census.py
	$(PYTHON) tests/records.py
	build/symmetry > build/symmetry.csv
	diff -u results/symmetry.csv build/symmetry.csv
	build/orbits > build/orbits.csv
	diff -u results/symmetry.csv build/orbits.csv
	build/bound 13 9 > build/through-9.txt
	diff -u results/through-9.txt build/through-9.txt
	build/reference 9 > build/reference-9.txt
	diff -u results/reference-9.txt build/reference-9.txt
	build/ledger 13 9 > build/pairs-9.raw
	$(PYTHON) tools/verify_run.py pairs 9 build/pairs-9.raw
	build/triangles 13 9 $(OMP_NUM_THREADS) > build/triangles-9.raw
	$(PYTHON) tools/verify_run.py triangles 9 build/triangles-9.raw
	$(PYTHON) tools/check_grid.py examples/twelve.txt
	$(PYTHON) tools/check_grid.py examples/fourteen.txt --side 14

extended: build/bound build/triangles build/threshold build/forward
	$(PYTHON) tests/threshold.py --extended
	$(PYTHON) tests/shifted.py --extended
	$(PYTHON) tests/large_grids.py --direct
	$(PYTHON) tests/check.py --extended
	$(PYTHON) tests/triangle_controls.py --extended
	$(PYTHON) tests/six_geometry.py --extended

audit:
	$(PYTHON) tools/audit.py

symmetric: build/symmetry build/orbits
	$(PYTHON) tools/symmetric.py --replay

compare10: build/bound build/ledger build/triangles
	build/bound 13 10 > build/through-10.txt
	diff -u results/through-10.txt build/through-10.txt
	build/ledger 13 10 > build/pairs-10.raw
	$(PYTHON) tools/verify_run.py pairs 10 build/pairs-10.raw
	build/triangles 13 10 $(OMP_NUM_THREADS) > build/triangles-10.raw
	$(PYTHON) tools/verify_run.py triangles 10 build/triangles-10.raw

reference10: build/reference
	build/reference 10 > build/reference-10.txt
	diff -u results/reference-10.txt build/reference-10.txt

replay11: build/ledger build/triangles
	$(PYTHON) tools/replay.py decisions

profile: build/ledger build/triangles
	$(PYTHON) tools/replay.py coverage

square-sizes: build/square_sizes
	build/square_sizes > build/sizes.raw
	$(PYTHON) tools/square_sizes.py --replay build/sizes.raw --independent

threshold: build/threshold
	$(PYTHON) tools/replay.py threshold

forward: build/forward
	$(PYTHON) tools/replay.py forward

all-sides: build/shells build/prefix_check
	$(PYTHON) tools/prime_cover.py
	build/shells 40000 > build/shells.txt
	diff -q results/all-sides.txt build/shells.txt
	build/prefix_check 40000 results/all-sides.txt

reproduce: test extended audit symmetric compare10 reference10 replay11 profile square-sizes threshold forward all-sides

# Coq 8.20.1 and its standard library. Kept separate from the compiled searches.
proof:
	sh tools/proof.sh 13
	sh tools/proof.sh 14

proof-square:
	sh tools/proof.sh 13 square
	sh tools/proof.sh 14 square

proof8:
	sh tools/proof.sh 13 8
	sh tools/proof.sh 14 8

proof9:
	sh tools/proof.sh 13 9
	sh tools/proof.sh 14 9

proof-doubling:
	sh tools/proof-doubling.sh

proof-shifted:
	sh tools/proof-shifted.sh

proof-large:
	PYTHON="$(PYTHON)" sh tools/proof-large.sh
