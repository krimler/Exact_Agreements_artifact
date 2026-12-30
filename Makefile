PYTHON ?= python3
.PHONY: all proofs tests quick
all: proofs tests
proofs:
	$(MAKE) -C formal
tests:
	$(PYTHON) -u sanity/normal_form.py
	$(PYTHON) -u sanity/gadget.py
	$(PYTHON) -u sanity/selector_check.py
quick:
	$(PYTHON) -u sanity/selector_check.py 1 40 20 20
