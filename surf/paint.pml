// The figures at a time, as the objects of lib/scene.pml.
include lib.bool
include lib.option
include lib.string
include lib.chars
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.float64
include lib.shader
include lib.shader_row
include lib.picture
include lib.scene
include surf.expression
include surf.term
include surf.shape
include surf.surface
include surf.figures
include surf.file
include surf.declaration

// The shapes of some terms: nothing if one of them has a function of x, y or z.
type shapes = [ Some_wrong ; Shapes of { shapes : list⟨shape⟩ ; given : given } ]
val rec shapes_of : list⟨term⟩ ⇒ given ⇒ shapes = fun l g {
  case l { [] → Shapes[{ shapes = [], given = g }] | t :: l →
    case shape_of t g { Not_shape → Some_wrong | Shaped[r] →
      case shapes_of l r.given { Some_wrong → Some_wrong | Shapes[s] → Shapes[{ shapes = r.shape :: s.shapes, given = s.given }] } } } }
val give_color : color3 ⇒ given ⇒ given = fun c g { give c.blue (give c.green (give c.red g)) }
type some_lines = [ Wrong_line ; Lines of { lines : list⟨line⟩ ; given : given } ]
val rec lines_of : list⟨curve⟩ ⇒ given ⇒ some_lines = fun l g {
  case l { [] → Lines[{ lines = [], given = g }] | c :: l →
    case shape_of c.function (give c.width (give_color c.color g)) { Not_shape → Wrong_line | Shaped[r] →
      case lines_of l r.given { Wrong_line → Wrong_line | Lines[s] →
        Lines[{ lines = { shape = r.shape, color = g.count, width = g.count + 3u64 } :: s.lines, given = s.given }] } } } }

type both_given = { given : given ; around : option⟨uint64⟩ }
type picture_of = { painted : painted ; given : list⟨term⟩ }
val painted_of : figure ⇒ option⟨picture_of⟩ = fun f {
  let g = give (case f.opacity { None → Constant[1f64] | Some[t] → t }) (give_color f.back (give_color f.color { terms = [], count = 0u64 }));
  let opacity : option⟨uint64⟩ = case f.opacity { None → None | Some[_] → Some[6u64] };
  case shape_of f.function g { Not_shape → None | Shaped[r] →
    case shapes_of f.bounds r.given { Some_wrong → None | Shapes[b] →
      case lines_of f.curves b.given { Wrong_line → None | Lines[c] →
        let g = c.given; let g : both_given = case f.around { None → { given = g, around = None }
          | Some[b] → { given = give b.radius (give b.z (give b.y (give b.x g))), around = Some[g.count] } };
        Some[{ painted = { shape = r.shape, bounds = b.shapes, lines = c.lines, color = 0u64, back = 3u64, opacity = opacity, around = g.around }, given = rev_app g.given.terms [] }] } } } }
// All the figures in one brush, which does not depend on the view or on the time: it is made once. [given] are the terms whose values are given to
// the shader, after the 12 numbers of the view.
type ready = ∃n, { count : n∈nat ; brush : brush⟨row⟨n⟩⟩ ; given : list⟨term⟩ }
type gathered = { items : list⟨surface_part⟩ ; given : list⟨term⟩ ; clear : uint64 }
val rec gather : list⟨figure⟩ ⇒ uint64 ⇒ gathered = fun l first {
  case l { [] → { items = [], given = [], clear = 0u64 } | f :: l →
    if f.hidden { gather l first } else { case painted_of f { None → gather l first | Some[p] →
      let r = gather l (first + length_of p.given); let e = p.painted;
      { items = { painted = e, first = first } :: r.items, given = app p.given r.given, clear = r.clear + (case e.opacity { None → 0u64 | Some[_] → degree_of e.shape }) } } } } }
val ready_with : ∀n∈nat, room 0u64 n ⇒ uint64 ⇒ gathered ⇒ ready = fun n h size g {
  let layout : layout⟨row⟨n⟩⟩ = row_layout n {} size; let shape : shader⟨row⟨n⟩⟩ = surfaces g.items;
  let b : brush⟨row⟨n⟩⟩ = new_brush shape layout g.clear; { count = n, brush = b, given = g.given } }
val ready_of : list⟨figure⟩ ⇒ option⟨ready⟩ = fun l {
  let g = gather l 12u64; let n = 12 +ₙ length g.given; if room 0u64 n && not (no_more g.items) { Some[ready_with n {} (12u64 + length_of g.given) g] } else { None } }
// Half of the height that is seen at the distance 1 from the eye, divided by half of the number of lines, is the size of a pixel there.
val moment_of : view⟨float32⟩ ⇒ float64 ⇒ moment = fun v time {
  let pixel = 2f32 /ᶠ₃₂ (eye_distance *ᶠ₃₂ v.tall); let k : float32 ⇒ float64 = fun c { f32_to_f64 (0f32 -ᶠ₃₂ pixel *ᶠ₃₂ c) };
  { time = time, base = f32_to_f64 (2f32 *ᶠ₃₂ v.far /ᶠ₃₂ v.tall), right = k v.c1, up = k v.c2, front = k v.c3 } }
val object_of : ∀m, view⟨float32⟩ ⇒ moment ⇒ ready ⇒ option⟨object⟨m⟩⟩ = fun v time f {
  let l = view_list v (map (fun t { f32_of_f64 (value_at time t) }) f.given);
  let n = length l; let m = f.count; if nat_eq n m { use nat_eq_same n m {}; Some[{ brush = f.brush, values = l, click = None }] } else { None } }
val objects_of : ∀m, view⟨float32⟩ ⇒ float64 ⇒ option⟨ready⟩ ⇒ scene⟨m⟩ = fun v time r {
  case r { None → [] | Some[f] → case object_of v (moment_of v time) f { None → [] | Some[o] → o :: [] } } }

// The scene at the step [n], from 1.
val rec scene_from : uint64 ⇒ scene_state ⇒ document ⇒ scene_state = fun n s d {
  case d { [] → s | i :: d →
    case i { Good[r] → scene_from n (declare n s r.meaning.kind r.meaning.body) d | Other[_] → scene_from n s d } } }
// What the window shows: the brush of the figures, and the rest of the scene.
type painted_scene = { definitions : list⟨definition⟩ ; brush : option⟨ready⟩ ; labels : list⟨text_label⟩ ; mistakes : list⟨mistake⟩ ; step : uint64 ; steps : uint64 }
val scene_of : document ⇒ uint64 ⇒ painted_scene = fun d n {
  let s = scene_from n empty_scene d; { definitions = s.definitions, brush = ready_of s.figures, labels = s.labels, mistakes = s.mistakes, step = n, steps = s.steps } }
