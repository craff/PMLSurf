// A surface where a polynomial is zero, seen from far away along z, and cut b2 a sphere of radius 3.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.string
include lib.shader
include lib.picture
include surf.polynomial

// The place of the surface: each line is a direction of the picture in the space. [far] is half of the height that is seen.
type view⟨v⟩ = { a1 : v ; a2 : v ; a3 : v ; b1 : v ; b2 : v ; b3 : v ; c1 : v ; c2 : v ; c3 : v ; far : v }
val view_layout : layout⟨view⟩ =
  { size = 10u64
  , write = fun u { u.a1 :: u.a2 :: u.a3 :: u.b1 :: u.b2 :: u.b3 :: u.c1 :: u.c2 :: u.c3 :: u.far :: [] }
  , read = fun f { { a1 = f 0u64, a2 = f 1u64, a3 = f 2u64, b1 = f 3u64, b2 = f 4u64, b3 = f 5u64, c1 = f 6u64, c2 = f 7u64, c3 = f 8u64, far = f 9u64 } }
  , law = fun u d { qed } }

// Walk on the ray from the front, in 64 steps, until the sign of the polynomial changes; then cut the last step in two, 8 times.
val rec refine : ∀v b p, list⟨finite⟩ ⇒ ops⟨v,b,p⟩ ⇒ (v ⇒ b) ⇒ v ⇒ v ⇒ (v ⇒ p) ⇒ p = fun l o past h t k {
  case l { [] → k t | x :: l → o.share (o.sub t (o.mul h (o.num x))) (fun u { o.share (o.choose (past u) u t) (fun t { refine l o past h t k }) }) } }
val halves : list⟨finite⟩ = 0.5f32 :: 0.25f32 :: 0.125f32 :: 0.0625f32 :: 0.03125f32 :: 0.015625f32 :: 0.0078125f32 :: 0.00390625f32 :: []
val surface : polynomial ⇒ shader⟨view⟩ = fun e o u x y {
  let n = o.num; let add = o.add; let mul = o.mul; let sub = o.sub;
  o.share (mul x u.far) (fun x { o.share (mul y u.far) (fun y {
  let line = fun a b c t { add (add (mul a x) (mul b y)) (mul c t) };
  let f = fun t { value o e (line u.a1 u.b1 u.c1 t) (line u.a2 u.b2 u.c2 t) (line u.a3 u.b3 u.c3 t) };
  o.share (sub (n 9f32) (add (mul x x) (mul y y))) (fun d {
  let inside = o.leq (n 0f32) d;
  o.share (o.sqrt (o.choose inside d (n 0f32))) (fun r {
  o.share (f r) (fun first {
  o.share (mul r (n 0.03125f32)) (fun h {
  let past = fun t { o.leq (mul (f t) first) (n 0f32) };
  o.share (o.repeat 64u64 r (fun t { o.choose (past t) t (sub t h) })) (fun t {
  let hit = o.both inside (past t);
  refine halves o past (sub (n 0f32) h) t (fun t {
  // the normal, from the differences
  let px = line u.a1 u.b1 u.c1 t; let py = line u.a2 u.b2 u.c2 t; let pz = line u.a3 u.b3 u.c3 t; let s = n 0.01f32;
  o.share (sub (value o e (add px s) py pz) (value o e (sub px s) py pz)) (fun nx {
  o.share (sub (value o e px (add py s) pz) (value o e px (sub py s) pz)) (fun ny {
  o.share (sub (value o e px py (add pz s)) (value o e px py (sub pz s))) (fun nz {
  o.share (add (add (mul nx nx) (mul ny ny)) (add (mul nz nz) (n 0.0000000001f32))) (fun q {
  // the light comes from above, on the left of the eye
  let l = fun a b c { add (add (mul a (n -0.35f32)) (mul b (n 0.5f32))) (mul c (n 0.79f32)) };
  o.share (o.div (add (add (mul nx (l u.a1 u.b1 u.c1)) (mul ny (l u.a2 u.b2 u.c2))) (mul nz (l u.a3 u.b3 u.c3))) (o.sqrt q)) (fun c {
  let light = add (n 0.25f32) (mul (n 0.75f32) (o.choose (o.leq (n 0f32) c) c (sub (n 0f32) c)));
  let front = o.leq (n 0f32) first;
  let color = fun a b { mul light (o.choose front (n a) (n b)) };
  o.place hit (add (n 0.5f32) (mul t (n -0.1f32))) (o.rgb (color 0.95f32 0.3f32) (color 0.65f32 0.6f32) (color 0.2f32 0.95f32))
  }) }) }) }) }) }) }) }) }) }) }) }) }) }
