// A surface where a function is zero, seen from far away along z, and cut by a sphere of radius 3.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.shader
include lib.picture
include surf.expression
include surf.term
include surf.shape
include surf.roots

// The place of the surfaces: each line is a direction of the picture in the space. [far] is half of the height that is seen, and
// [wide] the width of the picture divided by its height.
type view⟨v⟩ = { a1 : v ; a2 : v ; a3 : v ; b1 : v ; b2 : v ; b3 : v ; c1 : v ; c2 : v ; c3 : v ; far : v ; wide : v }
val view_list : ∀v, view⟨v⟩ ⇒ list⟨v⟩ ⇒ list⟨v⟩ = fun u l { u.a1 :: u.a2 :: u.a3 :: u.b1 :: u.b2 :: u.b3 :: u.c1 :: u.c2 :: u.c3 :: u.far :: u.wide :: l }
// The variables of the shader are the view, and then the numbers that are given.
val view_from : ∀v, (uint64 ⇒ v) ⇒ view⟨v⟩ = fun f {
  { a1 = f 0u64, a2 = f 1u64, a3 = f 2u64, b1 = f 3u64, b2 = f 4u64, b3 = f 5u64, c1 = f 6u64, c2 = f 7u64, c3 = f 8u64, far = f 9u64, wide = f 10u64 } }

// A curve on the surface: where another function is zero too. The colors are the numbers of their red part among the given ones, and then
// green and blue follow.
type line = { shape : shape ; color : uint64 ; width : uint64 }
// The surface is only seen where all the functions of [bounds] are not positive. [back] is the color of the other side.
type painted = { shape : shape ; bounds : list⟨shape⟩ ; lines : list⟨line⟩ ; color : uint64 ; back : uint64 }

type point3⟨v⟩ = { x : v ; y : v ; z : v }
val inner : ∀v b p, ops⟨v,b,p⟩ ⇒ point3⟨v⟩ ⇒ point3⟨v⟩ ⇒ v = fun o s t { o.add (o.add (o.mul s.x t.x) (o.mul s.y t.y)) (o.mul s.z t.z) }
// The value and the derivatives of a function at a point.
val slopes : ∀v b p q, ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ sharing⟨v,q⟩ ⇒ shape ⇒ point3⟨v⟩ ⇒ (v ⇒ point3⟨v⟩ ⇒ q) ⇒ q = fun o given share e s k {
  let v, q such that k : v ⇒ point3⟨v⟩ ⇒ q;
  let moved : v ⇒ finite ⇒ dual⟨v⟩ = fun a d { { f = a, d = o.num d } };
  value o given share e (moved s.x 1f32) (moved s.y 0f32) (moved s.z 0f32) (fun (a:dual⟨v⟩) {
  value o given share e (moved s.x 0f32) (moved s.y 1f32) (moved s.z 0f32) (fun (b:dual⟨v⟩) {
  value o given share e (moved s.x 0f32) (moved s.y 0f32) (moved s.z 1f32) (fun (c:dual⟨v⟩) { k a.f { x = a.d, y = b.d, z = c.d } }) }) }) }

val rec all_negative : ∀v b p, ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ list⟨shape⟩ ⇒ point3⟨v⟩ ⇒ b ⇒ (b ⇒ p) ⇒ p = fun o given l s c k {
  let v, b, p such that o : ops⟨v,b,p⟩; let fixed : v ⇒ dual⟨v⟩ = fun a { { f = a, d = o.num 0f32 } };
  case l { [] → k c | e :: l →
    value o given o.share e (fixed s.x) (fixed s.y) (fixed s.z) (fun (r:dual⟨v⟩) { all_negative o given l s (o.both c (o.leq r.f (o.num 0f32))) k }) } }
// The color of the surface, or the one of the last curve that goes near the point. [n] is the normal, of length 1.
val rec line_color : ∀v b p, ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ list⟨line⟩ ⇒ point3⟨v⟩ ⇒ point3⟨v⟩ ⇒ point3⟨v⟩ ⇒ (point3⟨v⟩ ⇒ p) ⇒ p = fun o given l s n c k {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32;
  case l { [] → k c | r :: l →
    slopes o given o.share r.shape s (fun (f:v) (g:point3⟨v⟩) {
      o.share (inner o g n) (fun m {
        // the slope along the surface gives the distance to the curve
        o.share (o.sub (inner o g g) (o.mul m m)) (fun q {
          let w = o.mul (given r.width) (o.num 0.02f32);
          o.share (o.choose (o.leq (o.mul f f) (o.mul (o.mul w w) q)) (o.num 1f32) zero) (fun near {
            let near = o.leq (o.num 0.5f32) near; let pick = fun i a { o.choose near (given (r.color + i)) a };
            o.share (pick 0u64 c.x) (fun x { o.share (pick 1u64 c.y) (fun y { o.share (pick 2u64 c.z) (fun z {
              line_color o given l s n { x = x, y = y, z = z } k }) }) }) }) }) }) }) } }

// The first point of the surface that is seen, among the [n] first ones of the ray.
val rec first_seen : ∀v b p, nat ⇒ ops⟨v,b,p⟩ ⇒ smooth⟨v⟩ ⇒ (v ⇒ (b ⇒ p) ⇒ p) ⇒ v ⇒ v ⇒ (b ⇒ v ⇒ p) ⇒ p = fun n o f good near far k {
  let v, b, p such that o : ops⟨v,b,p⟩;
  first_zero o f near far (fun (hit:b) (t:v) {
    case n { Zero → good t (fun (c:b) { k (o.both hit c) t }) | S[m] →
      good t (fun (c:b) {
        let yes = o.both hit c;
        // after a point that is not seen, the search goes on
        o.share (o.choose yes (o.num 1f32) (o.choose hit (o.num 0f32) (o.num 2f32))) (fun s {
          o.share (o.choose (o.leq s (o.num 0.5f32)) (o.add t (o.num 0.001f32)) far) (fun next {
            first_seen m o f good next far (fun (hit2:b) (u:v) {
              let first = o.both (o.leq (o.num 0.5f32) s) (o.leq s (o.num 1.5f32));
              o.share (o.choose first (o.num 1f32) (o.choose (o.both (o.leq s (o.num 0.5f32)) hit2) (o.num 1f32) (o.num 0f32))) (fun h {
                o.share (o.choose first t u) (fun t { k (o.leq (o.num 0.5f32) h) t }) }) }) }) }) }) } }) }

// The point of the ray at the distance [t] from the middle: x and y are in the picture.
val along_ray : ∀v b p, ops⟨v,b,p⟩ ⇒ view⟨v⟩ ⇒ v ⇒ v ⇒ v ⇒ point3⟨v⟩ = fun o u x y t {
  let at = fun a b c { o.sub (o.add (o.mul a x) (o.mul b y)) (o.mul c t) }; { x = at u.a1 u.b1 u.c1, y = at u.a2 u.b2 u.c2, z = at u.a3 u.b3 u.c3 } }
// The light comes from above, on the left of the eye.
val light_from : ∀v b p, ops⟨v,b,p⟩ ⇒ view⟨v⟩ ⇒ point3⟨v⟩ = fun o u {
  let at = fun a b c { o.add (o.add (o.mul a (o.num -0.35f32)) (o.mul b (o.num 0.5f32))) (o.mul c (o.num 0.79f32)) };
  { x = at u.a1 u.b1 u.c1, y = at u.a2 u.b2 u.c2, z = at u.a3 u.b3 u.c3 } }
val share_point : ∀v q, sharing⟨v,q⟩ ⇒ point3⟨v⟩ ⇒ (point3⟨v⟩ ⇒ q) ⇒ q = fun share s k {
  share s.x (fun x { share s.y (fun y { share s.z (fun z { k { x = x, y = y, z = z } }) }) }) }
// The point [s] of the surface, at the distance [t]. The color is the one of the side that is seen: [e.color] where the function is positive.
val paint_at : ∀v b p, painted ⇒ ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ view⟨v⟩ ⇒ point3⟨v⟩ ⇒ b ⇒ v ⇒ p = fun e o given u s seen t {
  let v, b, p such that o : ops⟨v,b,p⟩; let n = o.num; let zero = n 0f32;
  slopes o given o.share e.shape s (fun (_:v) (g:point3⟨v⟩) {
  o.share (o.div (n 1f32) (o.sqrt (o.add (inner o g g) (n 0.0000000001f32)))) (fun q {
  share_point o.share { x = o.mul q g.x, y = o.mul q g.y, z = o.mul q g.z } (fun (m:point3⟨v⟩) {
  o.share (inner o m (light_from o u)) (fun c {
  o.share (o.add (n 0.25f32) (o.mul (n 0.75f32) (o.choose (o.leq zero c) c (o.sub zero c)))) (fun bright {
  o.share (inner o m { x = u.c1, y = u.c2, z = u.c3 }) (fun side {
  let color = fun i { o.choose (o.leq zero side) (given (e.color + i)) (given (e.back + i)) };
  share_point o.share { x = color 0u64, y = color 1u64, z = color 2u64 } (fun (c:point3⟨v⟩) {
  line_color o given e.lines s m c (fun (c:point3⟨v⟩) {
  o.place seen (o.add (n 0.5f32) (o.mul t (n 0.1f32))) (o.rgb (o.mul bright c.x) (o.mul bright c.y) (o.mul bright c.z)) }) }) }) }) }) }) }) }) }

val tries_for : list⟨shape⟩ ⇒ nat = fun l { case l { [] → 0 | _ :: _ → 2 } }

val surface : painted ⇒ ∀v b p, ops⟨v,b,p⟩ ⇒ list⟨v⟩ ⇒ v ⇒ v ⇒ p = fun e o l x y {
  let v, b, p such that o : ops⟨v,b,p⟩; let n = o.num; let zero = n 0f32;
  let variable : uint64 ⇒ v = number_at zero l; let given : uint64 ⇒ v = fun i { variable (i + 11u64) }; let u : view⟨v⟩ = view_from variable;
  o.share (o.mul x (o.mul u.far u.wide)) (fun x { o.share (o.mul y u.far) (fun y {
  let f : smooth⟨v⟩ = fun share t k {
    let s = along_ray o u x y t; let moving : v ⇒ v ⇒ dual⟨v⟩ = fun a c { { f = a, d = o.sub zero c } };
    value o given share e.shape (moving s.x u.c1) (moving s.y u.c2) (moving s.z u.c3) (fun (r:dual⟨v⟩) { k r.f r.d }) };
  let good : v ⇒ (b ⇒ p) ⇒ p = fun t k { all_negative o given e.bounds (along_ray o u x y t) (o.leq zero zero) k };
  o.share (o.sub (n 9f32) (o.add (o.mul x x) (o.mul y y))) (fun d {
  let inside = o.leq (n 0.0001f32) d;
  o.share (o.sqrt (o.choose inside d (n 1f32))) (fun r {
  first_seen (tries_for e.bounds) o f good (o.sub zero r) r (fun (hit:b) (t:v) {
  share_point o.share (along_ray o u x y t) (fun (s:point3⟨v⟩) { paint_at e o given u s (o.both inside hit) t }) }) }) }) }) }) }
