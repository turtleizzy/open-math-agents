import HighPrimeDirectionKernel
import Mathlib.Tactic

/-! The positive real discriminant passes on one of the three
kernel-certified prime directions in each hard 3-adic residue class. -/
namespace ThreeCubesResearch.HighPrimeDirectionKernel
private abbrev normSq (v : Vec) := dot v v

private theorem normSq_nonneg (v : Vec) : 0 ≤ normSq v := by
  dsimp [normSq, dot]
  nlinarith only [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]

def rawDiscriminant (v : Row) (P : Vec) : ℤ :=
  (dot (squares v) P)^2 - 12*(v.q:ℤ)*
      (v.u*P.x^2+(3-v.u)*P.y^2+(3*v.h)*P.z^2)

private theorem adjugate_bound (A B C P : Vec) :
    (dot A (cross B C))^2 * normSq P ≤ 3*(
      normSq (cross B C)*(dot A P)^2+
      normSq (cross C A)*(dot B P)^2+
      normSq (cross A B)*(dot C P)^2) := by
  let U := cross B C
  let V := cross C A
  let W := cross A B
  let det := dot A U
  have x : U.x*(dot A P)+V.x*(dot B P)+W.x*(dot C P)=det*P.x := by dsimp [U,V,W,det,cross,dot];ring
  have y : U.y*(dot A P)+V.y*(dot B P)+W.y*(dot C P)=det*P.y := by dsimp [U,V,W,det,cross,dot];ring
  have z : U.z*(dot A P)+V.z*(dot B P)+W.z*(dot C P)=det*P.z := by dsimp [U,V,W,det,cross,dot];ring
  have cs (x y z : ℤ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  have h0 := cs (U.x*(dot A P)) (V.x*(dot B P)) (W.x*(dot C P))
  have h1 := cs (U.y*(dot A P)) (V.y*(dot B P)) (W.y*(dot C P))
  have h2 := cs (U.z*(dot A P)) (V.z*(dot B P)) (W.z*(dot C P))
  rw [x] at h0
  rw [y] at h1
  rw [z] at h2
  change det^2*normSq P≤3*(normSq U*(dot A P)^2+normSq V*(dot B P)^2+normSq W*(dot C P)^2)
  have final := add_le_add (add_le_add h0 h1) h2
  simp only [normSq,dot] at ⊢
  dsimp only [dot] at final
  linarith only [final]

private theorem single_bound (r : Row) (P : Vec) (h : rawDiscriminant r P≤0) :
    1000*(dot (squares r) P)^2 ≤ 12*(ht r)^2*normSq P := by
  let H := ht r
  let N := normSq P
  let A := r.u*P.x^2+(3-r.u)*P.y^2+(3*r.h)*P.z^2
  have hx : r.u≤H := (le_abs_self _).trans (le_max_left ..)
  have hy : 3-r.u≤H := (le_abs_self _).trans ((le_max_left ..).trans (le_max_right ..))
  have hz : 3*r.h≤H := (le_abs_self _).trans ((le_max_right ..).trans (le_max_right ..))
  have hp : 0≤H := (abs_nonneg _).trans (le_max_left ..)
  have hm : A≤H*N := by
    dsimp only [N,normSq,dot,A]
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg P.x),
      mul_le_mul_of_nonneg_right hy (sq_nonneg P.y),mul_le_mul_of_nonneg_right hz (sq_nonneg P.z)]
  have hs : 1000*(r.q:ℤ)≤H := r.height
  have hn : 0≤N := normSq_nonneg P
  have hpq : 0≤(r.q:ℤ) := Int.natCast_nonneg _
  have g := mul_le_mul_of_nonneg_left hm hpq
  have t := mul_le_mul_of_nonneg_right hs (mul_nonneg hp hn)
  change (dot (squares r) P)^2-12*(r.q:ℤ)*A≤0 at h
  change 1000*(dot (squares r) P)^2≤12*H^2*N
  nlinarith only [g,t,h]

theorem real_member (T : Triple) (P : Vec) (nz : 0 < dot P P) :
    0<rawDiscriminant T.a P ∨ 0<rawDiscriminant T.b P ∨ 0<rawDiscriminant T.c P := by
  by_contra! h
  let A := squares T.a
  let B := squares T.b
  let C := squares T.c
  let U := normSq (cross B C)
  let V := normSq (cross C A)
  let W := normSq (cross A B)
  let d := dot A (cross B C)
  let N := dot P P
  have big : 36*((ht T.a)^2*U+(ht T.b)^2*V+(ht T.c)^2*W)<1000*d^2 := T.real_bound
  have strict := mul_lt_mul_of_pos_right big nz
  have ha := mul_le_mul_of_nonneg_left (single_bound _ _ h.1) (normSq_nonneg (cross B C))
  have hb := mul_le_mul_of_nonneg_left (single_bound _ _ h.2.1) (normSq_nonneg (cross C A))
  have hc := mul_le_mul_of_nonneg_left (single_bound _ _ h.2.2) (normSq_nonneg (cross A B))
  have lower := adjugate_bound A B C P
  change U*(1000*(dot A P)^2)≤U*(12*(ht T.a)^2*N) at ha
  change V*(1000*(dot B P)^2)≤V*(12*(ht T.b)^2*N) at hb
  change W*(1000*(dot C P)^2)≤W*(12*(ht T.c)^2*N) at hc
  change d^2*N≤3*(U*(dot A P)^2+V*(dot B P)^2+W*(dot C P)^2) at lower
  change 36*((ht T.a)^2*U+(ht T.b)^2*V+(ht T.c)^2*W)*N<1000*d^2*N at strict
  nlinarith only [ha,hb,hc,lower,strict]

theorem high_prime (b : Fin 81) (c : Fin 27) (h : hard b.val c.val)
    (P : Vec) (nz : 0<dot P P) :
    ∃ v : Row, test v b.val c.val ∧ 0<rawDiscriminant v P := by
  obtain ⟨T,cover⟩ := uniform b c h
  have h₁ : test T.a b.val c.val = true ∧ test T.b b.val c.val = true ∧
      test T.c b.val c.val = true := by simpa only [covers,Bool.and_eq_true,and_assoc] using cover
  rcases real_member T P nz with good|good|good
  · exact ⟨T.a,h₁.1,good⟩
  · exact ⟨T.b,h₁.2.1,good⟩
  · exact ⟨T.c,h₁.2.2,good⟩

#print axioms real_member
#print axioms high_prime
end ThreeCubesResearch.HighPrimeDirectionKernel
