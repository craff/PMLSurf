// The figures at a time, as the objects of lib/scene.pml.
include lib.bool
include lib.option
include lib.string
include lib.chars
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs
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

type picture_of = { painted : painted ; given : list⟨term⟩ }
val painted_of : figure ⇒ option⟨picture_of⟩ = fun f {
  let g = give (case f.opacity { None → Constant[1f64] | Some[t] → t }) (give_color f.back (give_color f.color { terms = [], count = 0u64 }));
  let opacity : option⟨uint64⟩ = case f.opacity { None → None | Some[_] → Some[6u64] };
  case shape_of f.function g { Not_shape → None | Shaped[r] →
    case shapes_of f.bounds r.given { Some_wrong → None | Shapes[b] →
      case lines_of f.curves b.given { Wrong_line → None | Lines[c] →
        Some[{ painted = { shape = r.shape, bounds = b.shapes, lines = c.lines, color = 0u64, back = 3u64, opacity = opacity }, given = rev_app c.given.terms [] }] } } } }
val object_with : ∀m, ∀n∈nat, room 0u64 n ⇒ uint64 ⇒ painted ⇒ row⟨n,float32⟩ ⇒ object⟨m⟩ = fun n h size e u {
  let layout : layout⟨row⟨n⟩⟩ = row_layout n {} size; let shape : shader⟨row⟨n⟩⟩ = surface e; { shape = shape, layout = layout, values = u, clear = case e.opacity { None → 0u64 | Some[_] → degree_of e.shape }, click = None } }
// Half of the height that is seen at the distance 1 from the eye, divided by half of the number of lines, is the size of a pixel there.
val moment_of : view⟨float32⟩ ⇒ float64 ⇒ moment = fun v time {
  let pixel = 2f32 /ᶠ₃₂ (eye_distance *ᶠ₃₂ v.tall); let k : float32 ⇒ float64 = fun c { f32_to_f64 (0f32 -ᶠ₃₂ pixel *ᶠ₃₂ c) };
  { time = time, base = f32_to_f64 (2f32 *ᶠ₃₂ v.far /ᶠ₃₂ v.tall), right = k v.c1, up = k v.c2, front = k v.c3 } }
val object_of : ∀m, view⟨float32⟩ ⇒ moment ⇒ figure ⇒ option⟨object⟨m⟩⟩ = fun v time f {
  case painted_of f { None → None | Some[p] →
    let l = view_list v (map (fun t { f32_of_f64 (value_at time t) }) p.given); let n = length l;
    if room 0u64 n { Some[object_with n {} (length_of l) p.painted l] } else { None } } }
val rec objects_at : ∀m, view⟨float32⟩ ⇒ moment ⇒ list⟨figure⟩ ⇒ scene⟨m⟩ = fun v time l {
  case l { [] → [] | f :: l → let r = objects_at v time l; case object_of v time f { None → r | Some[o] → o :: r } } }
val objects_of : ∀m, view⟨float32⟩ ⇒ float64 ⇒ list⟨figure⟩ ⇒ scene⟨m⟩ = fun v time l { objects_at v (moment_of v time) l }

val rec scene_from : scene_state ⇒ document ⇒ scene_state = fun s d {
  case d { [] → s | i :: d →
    case i { Good[r] → scene_from (declare s r.meaning.kind r.meaning.body) d | Other[_] → scene_from s d } } }
