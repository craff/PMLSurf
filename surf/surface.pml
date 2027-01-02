// A surface where a function is zero, seen from an eye, and cut by a sphere of radius 3.
include lib.bool
include lib.nat
include lib.option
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

// The place of the surfaces: each line is a direction of the picture in the space. [far] is half of the height that is seen
// at the middle of the scene, [wide] the width of the picture divided by its height, and [tall] its number of lines.
type view⟨v⟩ = { a1 : v ; a2 : v ; a3 : v ; b1 : v ; b2 : v ; b3 : v ; c1 : v ; c2 : v ; c3 : v ; far : v ; wide : v ; tall : v }
val view_list : ∀v, view⟨v⟩ ⇒ list⟨v⟩ ⇒ list⟨v⟩ = fun u l { u.a1 :: u.a2 :: u.a3 :: u.b1 :: u.b2 :: u.b3 :: u.c1 :: u.c2 :: u.c3 :: u.far :: u.wide :: u.tall :: l }
// The variables of the shader are the view, and then the numbers that are given.
val view_from : ∀v, (uint64 ⇒ v) ⇒ view⟨v⟩ = fun f {
  { a1 = f 0u64, a2 = f 1u64, a3 = f 2u64, b1 = f 3u64, b2 = f 4u64, b3 = f 5u64, c1 = f 6u64, c2 = f 7u64, c3 = f 8u64, far = f 9u64, wide = f 10u64, tall = f 11u64 } }

// A curve on the surface: where another function is zero too. The colors are the numbers of their red part among the given ones, and then
// green and blue follow. The width is in pixels.
type line = { shape : shape ; color : uint64 ; width : uint64 }
// The surface is only seen where all the functions of [bounds] are not positive. [back] is the color of the other side, and
// [opacity] the number of the opacity among the given ones, if it is transparent. [around] is the one of a ball around a small object.
type painted = { shape : shape ; bounds : list⟨shape⟩ ; lines : list⟨line⟩ ; color : uint64 ; back : uint64 ; opacity : option⟨uint64⟩ ; around : option⟨uint64⟩ }

type point3⟨v⟩ = { x : v ; y : v ; z : v }
val inner : ∀v b p, ops⟨v,b,p⟩ ⇒ point3⟨v⟩ ⇒ point3⟨v⟩ ⇒ v = fun o s t { o.add (o.add (o.mul s.x t.x) (o.mul s.y t.y)) (o.mul s.z t.z) }
// The value and the derivatives of a function at a point.
val slopes : ∀v b p q, ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ sharing⟨v,q⟩ ⇒ shape ⇒ point3⟨v⟩ ⇒ (v ⇒ point3⟨v⟩ ⇒ q) ⇒ q = fun o given share e s k {
  let v, q such that k : v ⇒ point3⟨v⟩ ⇒ q;
  let moved : v ⇒ finite ⇒ dual⟨v⟩ = fun a d { { f = a, d = o.num d } };
  value o given share e (moved s.x 1f32) (moved s.y 0f32) (moved s.z 0f32) (fun (a:dual⟨v⟩) {
  value o given share e (moved s.x 0f32) (moved s.y 1f32) (moved s.z 0f32) (fun (b:dual⟨v⟩) {
  value o given share e (moved s.x 0f32) (moved s.y 0f32) (moved s.z 1f32) (fun (c:dual⟨v⟩) { k a.f { x = a.d, y = b.d, z = c.d } }) }) }) }

val rec all_negative : ∀v b p q, ops⟨v,b,p⟩ ⇒ sharing⟨v,q⟩ ⇒ (uint64 ⇒ v) ⇒ list⟨shape⟩ ⇒ point3⟨v⟩ ⇒ b ⇒ (b ⇒ q) ⇒ q = fun o share given l s c k {
  let v, b, p such that o : ops⟨v,b,p⟩; let fixed : v ⇒ dual⟨v⟩ = fun a { { f = a, d = o.num 0f32 } };
  case l { [] → k c | e :: l →
    value o given share e (fixed s.x) (fixed s.y) (fixed s.z) (fun (r:dual⟨v⟩) { all_negative o share given l s (o.both c (o.leq r.f (o.num 0f32))) k }) } }
// The color of the surface, or the one of the last curve that goes near the point: then the number that [k] receives is 1, and otherwise [solid]. [n] is the normal, of length 1.
// [pixel] is half of the size of a pixel at the point.
val rec line_color : ∀v b p, ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ v ⇒ list⟨line⟩ ⇒ point3⟨v⟩ ⇒ point3⟨v⟩ ⇒ point3⟨v⟩ ⇒ v ⇒ (point3⟨v⟩ ⇒ v ⇒ p) ⇒ p = fun o given pixel l s n c solid k {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32;
  case l { [] → k c solid | r :: l →
    slopes o given o.share r.shape s (fun (f:v) (g:point3⟨v⟩) {
      o.share (inner o g n) (fun m {
        // the slope along the surface gives the distance to the curve
        o.share (o.sub (inner o g g) (o.mul m m)) (fun q {
          let w = o.mul (given r.width) pixel;
          o.share (o.choose (o.leq (o.mul f f) (o.mul (o.mul w w) q)) (o.num 1f32) zero) (fun near {
            let near = o.leq (o.num 0.5f32) near; let pick = fun i a { o.choose near (given (r.color + i)) a };
            o.share (pick 0u64 c.x) (fun x { o.share (pick 1u64 c.y) (fun y { o.share (pick 2u64 c.z) (fun z { o.share (o.choose near (o.num 1f32) solid) (fun solid {
              line_color o given pixel l s n { x = x, y = y, z = z } solid k }) }) }) }) }) }) }) }) } }

// The first point of the surface that is seen, among the [n] first ones of the ray.
val rec first_seen : ∀v b p q, nat ⇒ ops⟨v,b,p⟩ ⇒ steps⟨v,b,q⟩ ⇒ smooth⟨v⟩ ⇒ (v ⇒ (b ⇒ q) ⇒ q) ⇒ v ⇒ v ⇒ (b ⇒ v ⇒ q) ⇒ q = fun n o w f good near far k {
  let v, b, p such that o : ops⟨v,b,p⟩;
  first_zero o w f near far (fun (hit:b) (t:v) {
    case n { Zero → good t (fun (c:b) { k (o.both hit c) t }) | S[m] →
      good t (fun (c:b) {
        let yes = o.both hit c;
        // after a point that is not seen, the search goes on
        w.share (o.choose yes (o.num 1f32) (o.choose hit (o.num 0f32) (o.num 2f32))) (fun s {
          w.share (o.choose (o.leq s (o.num 0.5f32)) (o.add t (o.num 0.001f32)) far) (fun next {
            first_seen m o w f good next far (fun (hit2:b) (u:v) {
              let first = o.both (o.leq (o.num 0.5f32) s) (o.leq s (o.num 1.5f32));
              w.share (o.choose first (o.num 1f32) (o.choose (o.both (o.leq s (o.num 0.5f32)) hit2) (o.num 1f32) (o.num 0f32))) (fun h {
                w.share (o.choose first t u) (fun t { k (o.leq (o.num 0.5f32) h) t }) }) }) }) }) }) } }) }

// The same for a polynomial of degree 2 at most, which 3 values determine: a t² + b t + c. Both zeros are computed without a difference of near numbers.
// When there is no zero, or only one, the other result is not a number between [near] and [far].
val seen_quadric : ∀v b p q, ops⟨v,b,p⟩ ⇒ steps⟨v,b,q⟩ ⇒ smooth⟨v⟩ ⇒ (v ⇒ (b ⇒ q) ⇒ q) ⇒ v ⇒ v ⇒ (b ⇒ v ⇒ q) ⇒ q = fun o e f good near far k {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32; let half = o.num 0.5f32; let nothing = o.num 1000000f32;
  f e.share zero (fun (c:v) (_:v) { f e.share (o.num 1f32) (fun (g:v) (_:v) { f e.share (o.num -1f32) (fun (h:v) (_:v) {
  e.share (o.sub (o.mul half (o.add g h)) c) (fun a { e.share (o.mul half (o.sub g h)) (fun m {
  e.share (o.sub (o.mul m m) (o.mul (o.num 4f32) (o.mul a c))) (fun d {
  let real = o.leq zero d;
  e.share (o.sqrt (o.choose real d zero)) (fun w {
  e.share (o.mul (o.num -0.5f32) (o.add m (o.choose (o.leq zero m) w (o.sub zero w)))) (fun z {
  let q such that k : b ⇒ v ⇒ q;
  let in_range : v ⇒ (v ⇒ q) ⇒ q = fun t next {
    good t (fun (c:b) { e.share (o.choose (o.both (o.both real (o.both (o.leq near t) (o.leq t far))) c) t nothing) next }) };
  e.share (o.div z a) (fun t { e.share (o.div c z) (fun u {
  in_range t (fun t { in_range u (fun u { e.share (o.choose (o.leq t u) t u) (fun t { k (o.leq t far) t }) }) }) }) }) }) }) }) }) }) }) }) }) }

// The height that is seen is 45 degrees: the eye is at this distance, for a height of 2.
val eye_distance : finite = 2.4142135f32
// How [point] moves when [t] increases: [x] and [y] are the point of the picture, and [near] is 1 divided by the distance of the eye.
val ray_slope : ∀v b p, ops⟨v,b,p⟩ ⇒ view⟨v⟩ ⇒ v ⇒ v ⇒ v ⇒ point3⟨v⟩ = fun o u near x y {
  let at = fun a b c { o.sub (o.mul near (o.add (o.mul a x) (o.mul b y))) c }; { x = at u.a1 u.b1 u.c1, y = at u.a2 u.b2 u.c2, z = at u.a3 u.b3 u.c3 } }
// The point of the ray that is [t] behind the middle of the scene.
val along_ray : ∀v b p, ops⟨v,b,p⟩ ⇒ view⟨v⟩ ⇒ point3⟨v⟩ ⇒ v ⇒ v ⇒ v ⇒ point3⟨v⟩ = fun o u r x y t {
  let at = fun a b r { o.add (o.add (o.mul a x) (o.mul b y)) (o.mul r t) }; { x = at u.a1 u.b1 r.x, y = at u.a2 u.b2 r.y, z = at u.a3 u.b3 r.z } }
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
  o.share (o.mul (n eye_distance) u.far) (fun eye {
  let front : point3⟨v⟩ = { x = u.c1, y = u.c2, z = u.c3 };
  o.share (o.sub (o.mul eye (inner o m front)) (inner o m s)) (fun side {
  o.share (o.div (o.sub eye (inner o s front)) (o.mul (n eye_distance) u.tall)) (fun pixel {
  let color = fun i { o.choose (o.leq zero side) (given (e.color + i)) (given (e.back + i)) };
  share_point o.share { x = color 0u64, y = color 1u64, z = color 2u64 } (fun (c:point3⟨v⟩) {
  line_color o given pixel e.lines s m c zero (fun (c:point3⟨v⟩) (solid:v) {
  // the curves are never transparent
  let clear = fun p { case e.opacity { None → p | Some[i] → o.clear (o.choose (o.leq (n 0.5f32) solid) (n 1f32) (given i)) p } };
  clear (o.place seen (o.add (n 0.5f32) (o.mul t (n 0.1f32))) (o.rgb (o.mul bright c.x) (o.mul bright c.y) (o.mul bright c.z))) }) }) }) }) }) }) }) }) }) }) }

val tries_for : list⟨shape⟩ ⇒ nat = fun l { case l { [] → 0 | _ :: _ → 2 } }

// The number of a surface.
val whole_number : uint64 ⇒ finite = fun n { let x = f32_of_u64 n; if is_finite x { x } else { 0f32 } }
// The ray of a point of the picture: [r] is its direction, and the search goes from [start] to [stop], if [inside].
type ray⟨v,b⟩ = { r : point3⟨v⟩ ; x : v ; y : v ; inside : b ; start : v ; stop : v }
val with_ray : ∀v b p, ops⟨v,b,p⟩ ⇒ view⟨v⟩ ⇒ v ⇒ v ⇒ (ray⟨v,b⟩ ⇒ p) ⇒ p = fun o u x y k {
  let v, b, p such that o : ops⟨v,b,p⟩; let n = o.num; let zero = n 0f32;
  o.share (o.mul x (o.mul u.far u.wide)) (fun x { o.share (o.mul y u.far) (fun y {
  o.share (o.div (n 1f32) (o.mul (n eye_distance) u.far)) (fun near {
  share_point o.share (ray_slope o u near x y) (fun (r:point3⟨v⟩) {
  // where the ray enters in the sphere, and where it leaves it: (x² + y²) (1 + t near)² + t² = 9
  o.share (o.add (o.mul x x) (o.mul y y)) (fun q {
  o.share (o.mul q near) (fun h { o.share (o.add (n 1f32) (o.mul h near)) (fun a {
  o.share (o.sub (o.mul h h) (o.mul a (o.sub q (n 9f32)))) (fun d {
  let inside = o.leq (n 0.0001f32) d;
  o.share (o.sqrt (o.choose inside d (n 1f32))) (fun w {
  o.share (o.div (o.sub (o.sub zero h) w) a) (fun enter { o.share (o.div (n -0.95f32) near) (fun first {
  // the search begins in front of the eye, in the sphere, and behind what is already seen
  let largest = fun a b { o.choose (o.leq a b) b a };
  o.share (largest enter (largest first (o.add (o.mul (o.sub o.behind (n 0.5f32)) (n 10f32)) (n 0.003f32)))) (fun start { o.share (o.div (o.sub w h) a) (fun stop {
  k { r = r, x = x, y = y, inside = inside, start = start, stop = stop } }) }) }) }) }) }) }) }) }) }) }) }) }) }
// The first point of a surface that is seen on the ray, before [stop].
val search_surface : ∀v b p q, painted ⇒ ops⟨v,b,p⟩ ⇒ steps⟨v,b,q⟩ ⇒ (uint64 ⇒ v) ⇒ view⟨v⟩ ⇒ ray⟨v,b⟩ ⇒ v ⇒ (b ⇒ v ⇒ q) ⇒ q = fun e o w given u ray stop k {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32; let r = ray.r;
  let f : smooth⟨v⟩ = fun share t k {
    let s = along_ray o u r ray.x ray.y t; let moving : v ⇒ v ⇒ dual⟨v⟩ = fun a d { { f = a, d = d } };
    value o given share e.shape (moving s.x r.x) (moving s.y r.y) (moving s.z r.z) (fun (r:dual⟨v⟩) { k r.f r.d }) };
  let q such that k : b ⇒ v ⇒ q;
  let good : v ⇒ (b ⇒ q) ⇒ q = fun t k { all_negative o w.share given e.bounds (along_ray o u r ray.x ray.y t) (o.leq zero zero) k };
  if is_quadric e.shape { seen_quadric o w f good ray.start stop k } else { first_seen (tries_for e.bounds) o w f good ray.start stop k } }

// Does the ray go near enough to the object, before the distance [best]? [i] is the number of the center and of the radius of a ball around it.
val is_near : ∀v b p q, ops⟨v,b,p⟩ ⇒ sharing⟨v,q⟩ ⇒ (uint64 ⇒ v) ⇒ view⟨v⟩ ⇒ ray⟨v,b⟩ ⇒ v ⇒ uint64 ⇒ (b ⇒ q) ⇒ q = fun o share given u ray best i k {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32; let r = ray.r; let s = along_ray o u r ray.x ray.y zero;
  let c : point3⟨v⟩ = { x = o.sub (given i) s.x, y = o.sub (given (i + 1u64)) s.y, z = o.sub (given (i + 2u64)) s.z };
  share (inner o r r) (fun a { share (inner o c r) (fun b { share (o.sub (o.mul (given (i + 3u64)) (given (i + 3u64))) (inner o c c)) (fun d {
    // the distance to the line, and then the first place where the line enters in the ball
    share (o.add (o.mul d a) (o.mul b b)) (fun e { let before = o.sub b (o.mul best a); k (o.both (o.leq zero e) (o.leq (o.mul before (o.choose (o.leq zero before) before zero)) e)) }) }) }) }) }

// All the surfaces in one shader: the numbers of a surface begin at [first].
type surface_part = { painted : painted ; first : uint64 }
val from_first : ∀v, (uint64 ⇒ v) ⇒ surface_part ⇒ uint64 ⇒ v = fun variable e i { variable (e.first + i) }
// Each surface is only searched in front of the best point of the other ones. [who] is the number of this surface, from 1.
val rec search_all : ∀v b p, list⟨surface_part⟩ ⇒ ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ view⟨v⟩ ⇒ ray⟨v,b⟩ ⇒ uint64 ⇒ v ⇒ v ⇒ (v ⇒ v ⇒ p) ⇒ p = fun l o variable u ray i best who k {
  let v, b, p such that o : ops⟨v,b,p⟩;
  case l { [] → k best who | e :: l →
    let given = from_first variable e; let always = o.leq (o.num 0f32) (o.num 0f32);
    let found : computed⟨v,b⟩ = fun w k {
      search_surface e.painted o w given u ray best (fun (hit:b) (t:v) { w.share (o.choose hit (o.num 1f32) (o.num 0f32)) (fun hit {
        let hit = o.leq (o.num 0.5f32) hit; k (o.choose hit t best) (o.choose hit (o.num (whole_number (i + 1u64))) who) }) }) };
    let go : b ⇒ p = fun near { o.compute near best who found (fun best who { search_all l o variable u ray (i + 1u64) best who k }) };
    case e.painted.around { None → go always | Some[a] → is_near o o.share given u ray best a go } } }
// The surfaces as the leaves of a tree, where the numbers that are less than [from] are on the left: the card does not accept too many conditions
// one in the other.
type rec choice_tree = [ Leaf of surface_part ; Fork of { from : uint64 ; left : choice_tree ; right : choice_tree } ]
type numbered = { tree : choice_tree ; first_number : uint64 }
val rec leaves_of : list⟨surface_part⟩ ⇒ uint64 ⇒ list⟨numbered⟩ = fun l i { case l { [] → [] | e :: l → { tree = Leaf[e], first_number = i } :: leaves_of l (i + 1u64) } }
val rec join_pairs : list⟨numbered⟩ ⇒ list⟨numbered⟩ = fun l {
  case l { [] → [] | a :: l → case l { [] → a :: [] | b :: l →
    { tree = Fork[{ from = b.first_number, left = a.tree, right = b.tree }], first_number = a.first_number } :: join_pairs l } } }
val rec one_tree : nat ⇒ list⟨numbered⟩ ⇒ option⟨choice_tree⟩ = fun n l {
  case l { [] → None | a :: m → case m { [] → Some[a.tree] | _ :: _ → case n { Zero → None | S[n] → one_tree n (join_pairs l) } } } }
val rec paint_one : ∀v b p, choice_tree ⇒ ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ view⟨v⟩ ⇒ point3⟨v⟩ ⇒ v ⇒ v ⇒ p = fun e o variable u s t who {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32;
  case e {
    Leaf[e] → paint_at e.painted o (from_first variable e) u s (o.leq zero zero) t
    Fork[f] → o.either (o.leq (o.num (whole_number f.from)) who) (fun _ { paint_one f.right o variable u s t who }) (fun _ { paint_one f.left o variable u s t who }) } }
val surfaces : list⟨surface_part⟩ ⇒ ∀v b p, ops⟨v,b,p⟩ ⇒ list⟨v⟩ ⇒ v ⇒ v ⇒ p = fun e o l x y {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32;
  let variable : uint64 ⇒ v = number_at zero l; let u : view⟨v⟩ = view_from variable;
  let nothing = fun _ { o.place (o.leq (o.num 1f32) zero) zero (o.rgb zero zero zero) };
  with_ray o u x y (fun (ray:ray⟨v,b⟩) {
    o.either (o.both ray.inside (o.leq ray.start ray.stop))
      (fun _ { search_all e o variable u ray 0u64 ray.stop zero (fun (t:v) (who:v) { o.either (o.leq (o.num 0.5f32) who) (fun _ {
        share_point o.share (along_ray o u ray.r ray.x ray.y t) (fun (s:point3⟨v⟩) {
          case one_tree (length e) (leaves_of e 1u64) { None → nothing {} | Some[tree] → paint_one tree o variable u s t who } }) }) nothing }) })
      nothing }) }
