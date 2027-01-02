// The first zero of a function on an interval, with the algorithm of CamlSurf: the cubic of Hermite, from the values and the derivatives at both
// ends, is accepted if it agrees with the function at its critical points and in the middle. Otherwise the interval is cut at the worst point.
// All of it is written with the operations of the shaders.
include lib.bool
include lib.list
include lib.uint64
include lib.float32
include lib.shader

// A function with its derivative; [q] is the result of what uses them.
type smooth⟨v⟩ = ∀q, (v ⇒ (v ⇒ q) ⇒ q) ⇒ v ⇒ (v ⇒ v ⇒ q) ⇒ q

// The interval from [a] to [b], the function and its derivative at both ends. [state] is 0 during the search, 1 if the function has one zero
// between [a] and [b], and 2 if there is none.
type search⟨v⟩ = { a : v ; fa : v ; da : v ; b : v ; fb : v ; db : v ; state : v }
val search_layout : layout⟨search⟩ =
  { size = 7u64, write = fun u { u.a :: u.fa :: u.da :: u.b :: u.fb :: u.db :: u.state :: [] }
  , read = fun f { { a = f 0u64, fa = f 1u64, da = f 2u64, b = f 3u64, fb = f 4u64, db = f 5u64, state = f 6u64 } }
  , law = fun u d { qed } }
// The zero is between [low] and [high], [t] is the next place to try and [move] the distance from the last one.
type cut⟨v⟩ = { low : v ; high : v ; sign : v ; t : v ; move : v }
val cut_layout : layout⟨cut⟩ =
  { size = 5u64, write = fun u { u.low :: u.high :: u.sign :: u.t :: u.move :: [] }
  , read = fun f { { low = f 0u64, high = f 1u64, sign = f 2u64, t = f 3u64, move = f 4u64 } }
  , law = fun u d { qed } }

// One step of the search until [far].
val search_step : ∀v b p, ops⟨v,b,p⟩ ⇒ smooth⟨v⟩ ⇒ v ⇒ loop_body⟨v,search⟩ = fun o f far share s next {
  let n = o.num; let add = o.add; let sub = o.sub; let mul = o.mul; let div = o.div; let zero = n 0f32; let pick = o.choose;
  let abs = fun x { pick (o.leq zero x) x (sub zero x) }; let tiny = n 0.00000000000000000001f32;
  share (sub s.b s.a) (fun c { share (sub s.fb s.fa) (fun e {
  // the cubic is fa + da u + k u^2 + m u^3
  share (div (sub (mul (n 3f32) e) (mul c (add (mul (n 2f32) s.da) s.db))) (mul c c)) (fun k {
  share (div (sub (mul c (add s.da s.db)) (mul (n 2f32) e)) (mul c (mul c c))) (fun m {
  // its critical points, if they are in the interval: no division by zero
  share (sub (mul k k) (mul (n 3f32) (mul s.da m))) (fun d {
  share (o.sqrt (pick (o.leq zero d) d zero)) (fun r {
  share (pick (o.leq zero k) (sub (sub zero k) r) (sub r k)) (fun t {
  let root = fun x y { o.both (o.leq zero d) (o.leq (add (abs x) tiny) (mul (n 0.999f32) (mul c (abs y)))) };
  let quotient = fun x y { let i = root x y; pick i (div x (pick i y (n 1f32))) (n -1f32) };
  share (quotient t (mul (n 3f32) m)) (fun x1 { share (quotient s.da t) (fun x2 {
  let in1 = o.leq tiny x1; let in2 = o.leq tiny x2; let part = fun x { mul c (n x) };
  share (pick in1 x1 (pick in2 x2 (part 0.25f32))) (fun u {
  share (pick (o.both in1 in2) x2 (pick (o.leq u (part 0.5f32)) (part 0.75f32) (part 0.25f32))) (fun w {
  share (pick (o.leq u w) u w) (fun p1 { share (pick (o.leq u w) w u) (fun p2 { share (part 0.5f32) (fun p3 {
  // how far the cubic is from the function at [p], without the unit of length
  let gap = fun p fp dp {
    let h = add s.fa (mul p (add s.da (mul p (add k (mul p m))))); let dh = add s.da (mul p (add (mul (n 2f32) k) (mul (n 3f32) (mul p m))));
    let square = fun x { mul x x }; let length = fun x y { add (add (square x) (square y)) tiny };
    div (mul (square (sub h fp)) (square (mul c (sub dh dp)))) (mul (length fp (mul c dh)) (length (mul c dp) (mul c dh))) };
  f share (add s.a p1) (fun f1 d1 { f share (add s.a p2) (fun f2 d2 { f share (add s.a p3) (fun f3 d3 {
  share (gap p1 f1 d1) (fun g1 { share (gap p2 f2 d2) (fun g2 { share (gap p3 f3 d3) (fun g3 {
  share (pick (o.leq g1 g2) g2 g1) (fun g { share (pick (o.leq g1 g2) p2 p1) (fun worst {
  share (pick (o.leq g g3) p3 worst) (fun worst {
  let bound = n 0.0005f32; let good = fun x y { pick (o.leq c (n 0.0001f32)) x (pick (o.both (o.leq g bound) (o.leq g3 bound)) x y) };
  // the first change of sign
  let change = fun x y { o.leq (mul x y) zero };
  let c1 = change s.fa f1; let c2 = change f1 f2; let c3 = change f2 s.fb;
  let first = fun x y z t { pick c1 x (pick c2 y (pick c3 z t)) };
  share (good (first (n 1f32) (n 1f32) (n 1f32) (pick (o.leq far s.b) (n 2f32) zero)) zero) (fun state {
  let found = o.both (o.leq (n 0.5f32) state) (o.leq state (n 1.5f32)); let after = add s.b (mul (n 2f32) c);
  share (good (pick (o.leq after far) after far) (add s.a worst)) (fun b { f share b (fun fb db {
  next { a = pick found (first s.a (add s.a p1) (add s.a p2) s.a) (good s.b s.a), fa = pick found (first s.fa f1 f2 s.fa) (good s.fb s.fa), da = good s.db s.da
       , b = pick found (first (add s.a p1) (add s.a p2) s.b s.b) b, fb = fb, db = db, state = state }
  }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }

// Give the first zero between [near] and [far], and if there is one.
val first_zero : ∀v b p q, ops⟨v,b,p⟩ ⇒ steps⟨v,b,q⟩ ⇒ smooth⟨v⟩ ⇒ v ⇒ v ⇒ (b ⇒ v ⇒ q) ⇒ q = fun o w f near far k {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32;
  f w.share near (fun fa da { f w.share far (fun fb db {
  w.loop search_layout 100u64 { a = near, fa = fa, da = da, b = far, fb = fb, db = db, state = zero }
    (fun (s:search⟨v⟩) { o.leq s.state zero }) (search_step o f far) (fun (s:search⟨v⟩) {
  // the tangent gives the next place, or the middle if the tangent leaves the interval
  let half = fun x y { o.mul (o.num 0.5f32) (o.add x y) }; let abs = fun x { o.choose (o.leq zero x) x (o.sub zero x) };
  w.loop cut_layout 24u64 { low = s.a, high = s.b, sign = s.fa, t = half s.a s.b, move = o.num 1f32 }
    (fun (c:cut⟨v⟩) { o.both (o.leq (o.num 0.5f32) s.state) (o.leq (o.num 0.000002f32) c.move) })
    (fun share (c:cut⟨v⟩) next { f share c.t (fun ft dt {
      let left = o.leq (o.mul ft c.sign) zero; share (o.choose left c.low c.t) (fun low { share (o.choose left c.t c.high) (fun high {
      // without a division: is |ft / dt| small enough?
      let slope = o.leq (abs ft) (o.mul (abs dt) (o.num 6f32)); share (o.sub c.t (o.div ft (o.choose slope (o.choose (o.leq (abs dt) zero) (o.num 1f32) dt) (o.num 1f32)))) (fun u {
      share (o.choose (o.both slope (o.both (o.leq low u) (o.leq u high))) u (half low high)) (fun t {
      next { low = low, high = high, sign = c.sign, t = t, move = abs (o.sub t c.t) } }) }) }) }) }) })
    (fun (c:cut⟨v⟩) { k (o.both (o.leq (o.num 0.5f32) s.state) (o.leq s.state (o.num 1.5f32))) c.t }) }) }) }) }
