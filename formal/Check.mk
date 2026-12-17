# Invoked from build/coq13 or build/coq14 by the main Makefile.
# coqdep generates prerequisites for the .vo files.
COQC ?= coqc
COQCHK ?= coqchk
CHECKS = CheckGrid Split Census Extension Rounded FullSquare$(SIDE)
ifeq ($(SIDE),13)
CHECKS += Examples
endif
ifeq ($(DIRECT),square)
CHECKS = FullSquare$(SIDE)
endif
ifeq ($(DIRECT),8)
CHECKS += Eight
endif
ifeq ($(DIRECT),9)
CHECKS += Eight Nine
endif
.PHONY: check
check: $(addsuffix .vo,$(CHECKS))
	$(COQCHK) -silent -bytecode-compiler yes -o $(CHECKS)

%.vo: %.v
	$(COQC) -q $<

include dependencies
