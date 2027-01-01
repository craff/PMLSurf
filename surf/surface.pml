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
include surf.roots

// The place of the surface: each line is a direction of the picture in the space. [far] is half of the height that is seen.
type view⟨v⟩ = { a1 : v ; a2 : v ; a3 : v ; b1 : v ; b2 : v ; b3 : v ; c1 : v ; c2 : v ; c3 : v ; far : v }
val view_layout : layout⟨view⟩ =
  { size = 10u64
  , write = fun u { u.a1 :: u.a2 :: u.a3 :: u.b1 :: u.b2 :: u.b3 :: u.c1 :: u.c2 :: u.c3 :: u.far :: [] }
  , read = fun f { { a1 = f 0u64, a2 = f 1u64, a3 = f 2u64, b1 = f 3u64, b2 = f 4u64, b3 = f 5u64, c1 = f 6u64, c2 = f 7u64, c3 = f 8u64, far = f 9u64 } }
  , law = fun u d { qed } }

val numbers_of : ∀v b p, ops⟨v,b,p⟩ ⇒ numbers⟨v⟩ = fun o { { num = o.num, add = o.add, sub = o.sub, mul = o.mul } }
val surface : polynomial ⇒ shader⟨view⟩ = fun e o u x y {
  let v, b, p such that o : ops⟨v,b,p⟩; let n = o.num; let add = o.add; let mul = o.mul; let sub = o.sub; let num = numbers_of o;
  o.share (mul x u.far) (fun x { o.share (mul y u.far) (fun y {
  // the ray: t goes from the eye to the back
  let at : v ⇒ v ⇒ v ⇒ v ⇒ v = fun a b c t { sub (add (mul a x) (mul b y)) (mul c t) };
  let point : v ⇒ v ⇒ v ⇒ v ⇒ dual⟨v⟩ = fun a b c t { { f = at a b c t, d = sub (n 0f32) c } };
  let f : smooth⟨v⟩ = fun share t k {
    value num share e (point u.a1 u.b1 u.c1 t) (point u.a2 u.b2 u.c2 t) (point u.a3 u.b3 u.c3 t) (fun (r:dual⟨v⟩) { k r.f r.d }) };
  o.share (sub (n 9f32) (add (mul x x) (mul y y))) (fun d {
  let inside = o.leq (n 0.0001f32) d;
  o.share (o.sqrt (o.choose inside d (n 1f32))) (fun r {
  first_zero o f (sub (n 0f32) r) r (fun (hit:b) (t:v) {
  // the normal: the derivatives along x, y and z
  let along : finite ⇒ finite ⇒ finite ⇒ (v ⇒ p) ⇒ p = fun a b c k {
    let moved : v ⇒ v ⇒ v ⇒ finite ⇒ dual⟨v⟩ = fun a b c d { { f = at a b c t, d = n d } };
    value num o.share e (moved u.a1 u.b1 u.c1 a) (moved u.a2 u.b2 u.c2 b) (moved u.a3 u.b3 u.c3 c) (fun (r:dual⟨v⟩) { k r.d }) };
  along 1f32 0f32 0f32 (fun nx { along 0f32 1f32 0f32 (fun ny { along 0f32 0f32 1f32 (fun nz {
  o.share (add (add (mul nx nx) (mul ny ny)) (add (mul nz nz) (n 0.0000000001f32))) (fun q {
  // the light comes from above, on the left of the eye
  let light : v ⇒ v ⇒ v ⇒ v = fun a b c { add (add (mul a (n -0.35f32)) (mul b (n 0.5f32))) (mul c (n 0.79f32)) };
  o.share (o.div (add (add (mul nx (light u.a1 u.b1 u.c1)) (mul ny (light u.a2 u.b2 u.c2))) (mul nz (light u.a3 u.b3 u.c3))) (o.sqrt q)) (fun c {
  let bright = add (n 0.25f32) (mul (n 0.75f32) (o.choose (o.leq (n 0f32) c) c (sub (n 0f32) c)));
  // the side that is seen: where the function is positive
  o.share (add (add (mul nx u.c1) (mul ny u.c2)) (mul nz u.c3)) (fun s {
  let color : finite ⇒ finite ⇒ v = fun a b { mul bright (o.choose (o.leq (n 0f32) s) (n a) (n b)) };
  o.place (o.both inside hit) (add (n 0.5f32) (mul t (n 0.1f32))) (o.rgb (color 0.95f32 0.3f32) (color 0.65f32 0.6f32) (color 0.2f32 0.95f32))
  }) }) }) }) }) }) }) }) }) }) }) }
