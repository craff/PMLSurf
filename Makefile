# PML must be installed ("make bin lib" and "sudo make install" in its directory), or: make PML=…/pml.exe PML_PATH=…
PML = pml
PREFIX = /usr/local
SOURCES = $(wildcard surf/*.pml)

pmlsurf: $(SOURCES)
	$(PML) --quiet -c surf/main.pml -o $@

.PHONY: run test install uninstall clean
run: pmlsurf
	./pmlsurf scenes/dandelin.surf

# The card draws the scenes in first.ppm and dandelin.ppm.
test: scene_test
	./scene_test

scene_test: $(SOURCES) tests/scene.pml
	$(PML) --quiet -c tests/scene.pml -o $@

install: pmlsurf
	mkdir -p $(DESTDIR)$(PREFIX)/bin $(DESTDIR)$(PREFIX)/share/pmlsurf
	cp pmlsurf $(DESTDIR)$(PREFIX)/bin/pmlsurf
	cp scenes/*.surf $(DESTDIR)$(PREFIX)/share/pmlsurf

uninstall:
	rm -f $(DESTDIR)$(PREFIX)/bin/pmlsurf
	rm -rf $(DESTDIR)$(PREFIX)/share/pmlsurf

clean:
	rm -f pmlsurf scene_test surf/*.pmi surf/*.mem tests/*.pmi tests/*.mem
