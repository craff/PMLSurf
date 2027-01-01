# PMLSurf

What is asked by the author: everything CamlSurf does, and points, axes and legends; the scene is read from a file, and it can also be
described with an interface, **with a proof that the file and the interface correspond**. The syntax of CamlSurf may change if it helps.

## The language

**Proposed**: each object has its own properties, after it. In CamlSurf, `color = …` changes the objects that come later, and blocks limit
it: to change one object in the interface, the program would have to change other lines. Here each declaration is alone, except for the names
that it uses.

```
# Comments stay where they are.
let a = 0.5;
let q(x, y, z) = x^2 + y^2 - z^2;       # the definitions are used by what follows
surface s = q(x, y, z) - a { color = (0.9, 0.6, 0.2); back = (0.3, 0.6, 0.9); bound = x^2 + y^2 + z^2 - 9; legend = "one sheet" };
curve c = y on s { color = (1, 1, 1); width = 1.5 };
point p = (1, 0, 0.5) { legend = "A" };
axes { length = 2; legend = ("x", "y", "z") };
view { turn = (0.3, 0.2, 0); far = 100 };
```

The expressions are the ones of CamlSurf, with `time`. What is not written has a default value.

## The document

**Proposed**: a list of declarations, and each one keeps its text *and* its meaning. The type says that they correspond:

```
type declaration = ∃t m, { text : t∈str ; meaning : m∈meaning | parse t ≡ Some[m] }
```

- A file is cut in declarations. The comments and the spaces stay in the texts, so the file is written back as the user wrote it.
- The interface shows the meaning. When the user changes a color or a polynomial there, only the text of this declaration changes:
  it becomes `print m`, and the lemma `parse (print m) ≡ Some[m]` gives the proof that the type asks for.
- When he changes the text, the meaning is computed again. A text that is not correct yet is kept beside, and the last correct one is drawn.

Then no state of the program can show something that is not in the file, for any order of the actions: this is the type of `step`.

What is to prove: `parse (print m) ≡ Some[m]`, first for the expressions and the numbers, and then for each declaration; and that the file is
the texts one after the other.

## The roots

Done in `surf/roots.pml`: the algorithm of CamlSurf (`solve.glsl`), to be compared with the article of the author. The derivative is not written: the
value of a polynomial is computed with its derivative, and each intermediate result once.

## The time

`time` is a variable of the scene, given to the shaders for each picture. In the interface: pause, back to 0, faster, slower.

**The example to reach** is the one of Dandelin: the two spheres that touch the cone and the plane, the conic as a curve on the plane and on the cone,
and the picture of the proof that it is a conic (the two distances along the cone), while the plane turns with `time`.

## The order

1. ~~The roots~~, then functions such as `sin` and `sqrt`.
2. The picture drawn by the graphics card.
3. The declarations with the proof of the expressions, files, several surfaces, colors.
4. The interface: the list of the objects, and a panel for the one that is chosen.
5. Curves on surfaces, transparency and `time`, then points, axes and legends: Dandelin.
