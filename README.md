# PMLSurf

Algebraic surfaces, with a graphical interface to write the polynomials, in
[PML](https://github.com/craff/pml). It follows [CamlSurf](https://github.com/craff/CamlSurf).

It is also the first program of the graphical toolkit of PML, which is in the library of PML (`lib/app.pml`, `lib/control.pml`...). The designs are in the repository of PML, on the branch `latest`:
[GRAPHIC_TOOLKIT.md](https://github.com/craff/pml/blob/latest/GRAPHIC_TOOLKIT.md) and
[C_INTERFACE.md](https://github.com/craff/pml/blob/latest/C_INTERFACE.md).

**What works**: a window with a polynomial in `x`, `y` and `z` and the surface where it is zero. The surface is turned with the mouse,
and the polynomial can be changed: the last correct one is shown. The same program runs on Linux (X11 and Wayland) and on Windows.

```
export PML_PATH=/path/to/pml        # the directory that contains lib
pml -c surf/main.pml -o pmlsurf && ./pmlsurf
```

- `surf/polynomial.pml`: reading a polynomial, and its value with any operations: numbers, or the text of a shader.
- `surf/surface.pml`: the surface, as a shader in PML. The type of the shaders refuses a loop without end or an infinite constant.
- `surf/main.pml`: the document, the messages, and the interface.

**Next**: the picture is computed by the processor, 0.4 s for 380 x 390 points. The same shader must go to the graphics card. Then files,
several surfaces, curves, colors, and the rest of CamlSurf.

- `master`: what is reviewed.
- `latest`: everything. It needs the branch `latest` of PML.
