# PMLSurf

Algebraic surfaces, with a graphical interface to write the polynomials, in
[PML](https://github.com/craff/pml). It follows [CamlSurf](https://github.com/craff/CamlSurf).

It is also the first program of the graphical toolkit of PML, which is in the library of PML (`lib/app.pml`, `lib/control.pml`...). The designs are in the repository of PML, on the branch `latest`:
[GRAPHIC_TOOLKIT.md](https://github.com/craff/pml/blob/latest/GRAPHIC_TOOLKIT.md) and
[C_INTERFACE.md](https://github.com/craff/pml/blob/latest/C_INTERFACE.md).

**What works**: a scene is written in a small language, and shown in a window with its time. It has surfaces, curves on a surface, points, segments and
axes, with definitions and `time`. The declarations are in a list, and the one that is chosen has a form: sliders for its colors, its size and its opacity, the names of the surfaces for a curve, and texts for the expressions only. Another page has the whole text, with colors. The scene can be read and written.
The view is the one of an eye, with an angle of 45 degrees. The sizes of the points, of the segments and of the curves are in pixels: they do not depend on the distance. The card draws the picture, with OpenGL. The scene is turned with the mouse, or with the ball.

With PML installed (`make bin lib` and `sudo make install` in the branch `latest` of PML):

```
make                                # pmlsurf
./pmlsurf scenes/dandelin.surf
./pmlsurf --help                    # the size of the window, the time, its speed…
```

F9 saves the picture in a file, F10 hides the interface or shows it again, F11 is for the full screen, and F12 shows what draws (X11 or Wayland, the card) and the number of pictures per second. Without installing PML:
`make PML=../pml/_build/default/src/pml.exe PML_PATH=../pml`.

```
let q(u, v, w) = u^2 + v^2 - w^2;
surface s = q(x, y, z) - 0.5, color = (0.95, 0.6, 0.2), bound = (z - 1.4, -1.4 - z);
curve c = z, on = s, width = 3.5;
point p = (sqrt(0.5), 0, 0), legend = "P";
```

A surface with `opacity = 0.5` is transparent. Its curves are not.

A scene can have several steps: an object with `from = 2, until = 4` is only seen from the step 2 to the step 4. The buttons `<` and `>`, or the keys F7 and F8,
show the previous step and the next one (`scenes/cone3.surf`, `scenes/quartic-M.surf`).

The text and the meaning of a declaration always correspond: this is its type (`surf/declaration.pml`). What the program writes is read again as the
same meaning (`text_law`), and a file that is opened and written again does not change (`file_law`).

- `surf/expression.pml`, `surf/words.pml`: reading and writing the expressions, and `surf/expression_proof.pml` for the proof.
- `surf/term.pml`, `surf/figures.pml`: the definitions, and what each declaration means.
- `surf/shape.pml`, `surf/surface.pml`, `surf/paint.pml`: a surface as a shader in PML. The type of the shaders refuses a loop without end.
- `surf/roots.pml`: the first zero of a function on a ray, with the algorithm of CamlSurf (cubic of Hermite, cut at the worst point).
- `surf/change.pml`, `surf/form.pml`: changing a declaration, and its form.
- `surf/main.pml`: the interface.
- `tests/scene.pml`: the scenes drawn by the card, in files.

**Next**: see [DESIGN.md](DESIGN.md). A surface that the function only touches, such as `(x^2 + y^2 + z^2 - 1)^2`, is not seen.
The other scenes of `scenes/` come from CamlSurf. Where CamlSurf has `sleep` and `remove`, they have steps.

- `master`: what is reviewed.
- `latest`: everything. It needs the branch `latest` of PML.
