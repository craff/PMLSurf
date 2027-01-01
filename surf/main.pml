// PMLSurf: a polynomial, and the surface where it is zero. The surface is turned with the mouse.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.int64
include lib.float32
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.shader
include lib.scene
include lib.event
include lib.control
include lib.field
include lib.app
include surf.polynomial
include surf.surface

// The last correct polynomial is shown while another one is being written.
// The picture is coarser while the surface is moving.
type document = { text : str ; polynomial : polynomial ; error : bool ; view : view⟨float32⟩ ; moving : bool }
type message = [ Write of str ; Turn of { right : uint64 ; down : uint64 } ; Stop ; Nearer ; Farther ]

type vector = { x : float32 ; y : float32 ; z : float32 }
val dot : vector ⇒ vector ⇒ float32 = fun u v { u.x *ᶠ₃₂ v.x +ᶠ₃₂ u.y *ᶠ₃₂ v.y +ᶠ₃₂ u.z *ᶠ₃₂ v.z }
// u + k v
val plus : vector ⇒ float32 ⇒ vector ⇒ vector = fun u k v { { x = u.x +ᶠ₃₂ k *ᶠ₃₂ v.x, y = u.y +ᶠ₃₂ k *ᶠ₃₂ v.y, z = u.z +ᶠ₃₂ k *ᶠ₃₂ v.z } }
val unit : vector ⇒ vector = fun u { let k = 1f32 /ᶠ₃₂ f32_sqrt (dot u u); { x = k *ᶠ₃₂ u.x, y = k *ᶠ₃₂ u.y, z = k *ᶠ₃₂ u.z } }
val cross : vector ⇒ vector ⇒ vector = fun u v {
  { x = u.y *ᶠ₃₂ v.z -ᶠ₃₂ u.z *ᶠ₃₂ v.y, y = u.z *ᶠ₃₂ v.x -ᶠ₃₂ u.x *ᶠ₃₂ v.z, z = u.x *ᶠ₃₂ v.y -ᶠ₃₂ u.y *ᶠ₃₂ v.x } }
// The object follows the mouse: a small turn, and the three directions are made orthogonal again.
val turn : view⟨float32⟩ ⇒ uint64 ⇒ uint64 ⇒ view⟨float32⟩ = fun v right down {
  let a = { x = v.a1, y = v.a2, z = v.a3 }; let b = { x = v.b1, y = v.b2, z = v.b3 }; let c = { x = v.c1, y = v.c2, z = v.c3 };
  let pixels = fun n { 0.01f32 *ᶠ₃₂ f32_of_i64 (i64_of_u64 n) };
  let c = unit (plus (plus c (0f32 -ᶠ₃₂ pixels right) a) (pixels down) b); let a = unit (plus a (0f32 -ᶠ₃₂ dot a c) c); let b = cross c a;
  { a1 = a.x, a2 = a.y, a3 = a.z, b1 = b.x, b2 = b.y, b3 = b.z, c1 = c.x, c2 = c.y, c3 = c.z, far = v.far } }

val resize : view⟨float32⟩ ⇒ float32 ⇒ view⟨float32⟩ = fun v k { { (v : view⟨float32⟩) with far = v.far *ᶠ₃₂ k } }
val write : str ⇒ document ⇒ document = fun s d {
  case parse_all s {
    Wrong[_] → { text = s, polynomial = d.polynomial, error = true, view = d.view, moving = false }
    Read[r]  → { text = s, polynomial = r.value, error = false, view = d.view, moving = false } } }
val seen_from : document ⇒ bool ⇒ view⟨float32⟩ ⇒ document = fun d moving v {
  { text = d.text, polynomial = d.polynomial, error = d.error, view = v, moving = moving } }
val step : message ⇒ document ⇒ document = fun m d {
  case m {
    Write[s] → write s d
    Turn[r]  → seen_from d true (turn d.view r.right r.down)
    Stop     → seen_from d false d.view
    Nearer   → seen_from d false (resize d.view 0.8f32)
    Farther  → seen_from d false (resize d.view 1.25f32) } }

val front : view⟨float32⟩ = { a1 = 1f32, a2 = 0f32, a3 = 0f32, b1 = 0f32, b2 = 1f32, b3 = 0f32, c1 = 0f32, c2 = 0f32, c3 = 1f32, far = 2f32 }
val first : str = "x^2 + y^2 - z^2 - 0.5"
val first_document : {} ⇒ document = fun _ {
  write first { text = first, polynomial = Number[1f32], error = false, moving = false, view = turn (turn front 60u64 0u64) 0u64 45u64 } }

val write_message : str ⇒ message = fun s { Write[s] }
val turn_message : uint64 ⇒ uint64 ⇒ message = fun x y { Turn[{ right = x, down = y }] }
val stop : message = Stop
val nearer : control⟨held,message⟩ = button "+" Nearer
val farther : control⟨held,message⟩ = button "–" Farther
val scene_of : document ⇒ scene⟨message⟩ = fun d { { shape = surface d.polynomial, layout = view_layout, values = d.view, click = None } :: [] }
val main : {} =
  try fail {
    let program : app⟨document,message⟩ =
      { start = first_document {}, step = step, finished = fun _ { false }, clock = no_clock
      , view = fun d {
          margin 10u64 (above (draggable turn_message stop (canvas (if d.moving { 4u64 } else { 1u64 }) 240u64 240u64 (scene_of d)))
            (beside (field 30u64 d.text write_message) (beside (label (if d.error { "?" } else { "= 0" })) (beside nearer farther)))) } };
    run_app program "PMLSurf" 400u64 450u64 fail
  } with e { print_str (error_name e); print "\n" }
