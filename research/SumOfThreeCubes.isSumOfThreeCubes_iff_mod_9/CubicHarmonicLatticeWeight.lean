import SquarefreeCubicSlopeLattices
import SquarefreeCubicWeightedError

/-! A bounded-support multilinear sieve weight on any translated prime-root
lattice, with its expected main term and a uniform error after multiplying
by the determinant p. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicLatticeWeight
open Finset PrimeDenominatorForms SquarefreeCubicDensities SquarefreeCubicSlopeLattices
  SquarefreeBonferroni
open scoped Classical

def hit (a b c d : ℤ) (z : ℤ×ℤ) (p : ℕ) := decide ((p:ℤ)∣value a b c d z.1 z.2)

theorem sandwich_error {m p X Z N S : ℕ} (mp : 0 < m) (_pp : 0<p) (sx : S ≤ m^2) (z : Z≤X)
    (lo : S*(X-Z)^2 ≤ (m^2*p)*N) (hi : (m^2*p)*N ≤ S*(X+Z)^2) :
    |(p:ℝ)*N-(X:ℝ)^2*((S:ℝ)/(m:ℝ)^2)|≤3*(X:ℝ)*Z := by
  have hm : 0<(m:ℝ)^2 := by positivity
  have hs : 0≤(S:ℝ)/(m:ℝ)^2 := by positivity
  have cap : (S:ℝ)/(m:ℝ)^2≤1 := (div_le_one hm).mpr (by exact_mod_cast sx)
  have l : (S:ℝ)*((X:ℝ)-Z)^2≤((m:ℝ)^2*p)*N := by
    have l' := Nat.cast_le (α:=ℝ).mpr lo
    simpa only [Nat.cast_mul,Nat.cast_sub z,Nat.cast_pow] using l'
  have h : (((m:ℝ)^2*p)*N)≤(S:ℝ)*((X:ℝ)+Z)^2 := by exact_mod_cast hi
  have low : (S:ℝ)/(m:ℝ)^2*((X:ℝ)-Z)^2≤(p:ℝ)*N := by
    rw [div_mul_eq_mul_div]; apply (div_le_iff₀ hm).mpr; linarith only [l]
  have high : (p:ℝ)*N ≤ (S:ℝ)/(m:ℝ)^2*((X:ℝ)+Z)^2 := by
    rw [div_mul_eq_mul_div]; apply (le_div_iff₀ hm).mpr; linarith only [h]
  have zR : (Z:ℝ)≤X := by exact_mod_cast z
  have zsq : (Z:ℝ)^2≤(X:ℝ)*Z := by simpa [pow_two] using mul_le_mul_of_nonneg_right zR (Nat.cast_nonneg Z)
  have const := mul_le_mul_of_nonneg_right cap (show 0≤(X:ℝ)*Z by positivity)
  have scaled := mul_le_mul_of_nonneg_left zsq hs
  rw [abs_le]
  constructor
  · linarith only [low,const,mul_nonneg hs (sq_nonneg (Z:ℝ)),show 0≤(X:ℝ)*Z by positivity]
  · linarith only [high,const,scaled]

theorem moment (a b c d : ℤ) {p R : ℕ} [Fact p.Prime] (r s : ZMod p)
    (rep : ∀ v : ZMod p, ∃ z : ℤ×ℤ, residue r z=v ∧ |z.1|≤(R:ℤ) ∧ |z.2|≤(R:ℤ))
    (x y : ℤ) (X : ℕ) (P : Finset ℕ) (prime : ∀l∈P,l.Prime) (out : p∉P)
    (level : 2*((∏l∈P,l)*(R+1)) ≤ X) :
    |(p:ℝ)*(∑z∈fiber r s x y X,∏l∈P,if hit a b c d z l then (1:ℝ) else 0) -
      (X:ℝ)^2*(∏l∈P,density a b c d l)| ≤ 6*(X:ℝ)*(∏l∈P,l)*(R+1) := by
  let m := ∏l∈P,l
  have mp : 0 < m := prod_pos fun l hl => (prime l hl).pos
  let : NeZero m := ⟨mp.ne'⟩
  have pprime : p.Prime := Fact.out
  have pm : ¬p∣m := by
    intro dv
    obtain ⟨l,hl,div⟩ := (pprime.prime.dvd_finsetProd_iff id).mp dv
    exact out (((Nat.prime_dvd_prime_iff_eq pprime (prime l hl)).mp div).symm ▸ hl)
  have munit : (m:ZMod p)≠0 := fun e => pm ((ZMod.natCast_eq_zero_iff ..).mp e)
  let S := roots m a b c d
  let G := grid x y X
  let actual := G.filter fun z => progressionMap m r z∈S ×ˢ {s}
  have eqn (z : ℤ×ℤ) : ((z.1:ZMod m),(z.2:ZMod m))∈S ↔ (m:ℤ)∣value a b c d z.1 z.2 := by
    simp only [S,roots,mem_filter,mem_univ,true_and]
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [value]
  have count : (∑z∈fiber r s x y X,∏l∈P,if hit a b c d z l then (1:ℝ) else 0)=actual.card := by
    have each (z : ℤ×ℤ) : (∏l∈P,if hit a b c d z l then (1:ℝ) else 0)=
        if ((z.1:ZMod m),(z.2:ZMod m))∈S then 1 else 0 := by
      simp only [eqn]
      by_cases div : (m:ℤ)∣value a b c d z.1 z.2
      · rw [if_pos div]; apply prod_eq_one
        intro l hl; simp [hit,(modulus_dvd P prime _).mp div l hl]
      · rw [if_neg div]
        obtain ⟨l,hl,miss⟩ : ∃l∈P, ¬(l:ℤ)∣value a b c d z.1 z.2 := by
          by_contra! all; exact div ((modulus_dvd P prime _).mpr all)
        exact prod_eq_zero hl (by simp [hit,miss])
    simp_rw [each]; rw [sum_boole]
    suffices eqSet : (fiber r s x y X).filter (fun z : ℤ×ℤ => ((z.1:ZMod m),(z.2:ZMod m))∈S) = actual by rw [eqSet]
    ext z
    simp [fiber,actual,G,progressionMap,and_assoc,and_comm,eq_comm]
  have model : (∏l∈P,density a b c d l)=(S.card:ℝ)/(m:ℝ)^2 := by
    rw [show S.card=rho a b c d m by rw [rho_pos_mod],rho_modulus a b c d P prime]
    simp [m,density,prod_div_distrib,prod_pow]
  have lim := progression_union_count r munit rep S s x y X
  have cardS : S.card ≤ m^2 := by
    have h := card_le_univ (s:=S); simpa [Fintype.card_prod,ZMod.card,pow_two] using h
  have rhs := sandwich_error mp pprime.pos cardS level lim.1 lim.2
  rw [count,model]
  convert rhs using 1
  push_cast; ring

theorem weighted (a b c d : ℤ) {p R : ℕ} [Fact p.Prime] (r s : ZMod p)
    (rep : ∀ v : ZMod p, ∃ z : ℤ×ℤ, residue r z=v ∧ |z.1|≤(R:ℤ) ∧ |z.2|≤(R:ℤ))
    (x y : ℤ) (X Q : ℕ) (P : Finset ℕ) (prime : ∀l∈P,l.Prime) (out : p∉P)
    (w : Finset ℕ→ℝ) (unit : ∀ t∈P.powerset, |w t|≤1)
    (level : ∀ t∈P.powerset, w t≠0 → (∏l∈t,l)≤Q) (room : 2*(Q*(R+1))≤X) :
    |(p:ℝ)*(∑z∈fiber r s x y X,evaluate P w (fun l => if hit a b c d z l then 1 else 0))-
      (X:ℝ)^2*evaluate P w (density a b c d)| ≤ 6*(X:ℝ)*Q^2*(R+1) := by
  let G := fiber r s x y X
  let T := P.powerset.filter (fun t => w t≠0)
  let f (z : ℤ×ℤ) (l : ℕ) := if hit a b c d z l then (1:ℝ) else 0
  let D (t : Finset ℕ) := (p:ℝ)*(∑z∈G,∏l∈t,f z l)-(X:ℝ)^2*(∏l∈t,density a b c d l)
  let q (t : Finset ℕ) := ∏l∈t,l
  have pr t (ht:t∈P.powerset) : ∀l∈t,l.Prime := fun l h => prime l (mem_powerset.mp ht h)
  have cardT : T.card≤Q := by
    apply le_trans (b:=(Ioc 0 Q).card)
    · apply card_le_card_of_injOn q
      · intro t ht; obtain ⟨h,nz⟩ := mem_filter.mp ht
        exact mem_Ioc.mpr ⟨prod_pos (fun l hl => (pr t h l hl).pos),level t h nz⟩
      · intro t ht v hv eqn
        exact modulus_injective (pr t (mem_filter.mp ht).1) (pr v (mem_filter.mp hv).1) eqn
    · simp
  have whole : (p:ℝ)*(∑z∈G,evaluate P w (f z))-(X:ℝ)^2*evaluate P w (density a b c d)=
      ∑t∈P.powerset,w t*D t := by
    simp only [evaluate]
    rw [sum_comm,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro t _
    rw [←mul_sum]
    dsimp only [D]
    ring
  have trim : (∑t∈T,w t*D t)=∑t∈P.powerset,w t*D t := by
    apply sum_subset (filter_subset ..)
    intro t ht miss
    have zero : w t=0 := by simpa [T,ht] using miss
    simp [zero]
  have bound (t : Finset ℕ) (ht : t∈T) : |w t*D t|≤6*(X:ℝ)*Q*(R+1) := by
    obtain ⟨h,nz⟩ := mem_filter.mp ht
    have l := level t h nz
    have max := moment a b c d r s rep x y X t (pr t h) (fun hp => out (mem_powerset.mp h hp))
      ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (R+1) l)).trans room)
    rw [abs_mul]
    calc _ ≤ |D t| := by simpa using mul_le_mul_of_nonneg_right (unit t h) (abs_nonneg (D t))
         _ ≤ _ := max.trans (by gcongr)
  change |(p:ℝ)*(∑z∈G,evaluate P w (f z))-(X:ℝ)^2*evaluate P w (density a b c d)|≤_
  rw [whole,←trim]
  calc _ ≤ ∑t∈T,|w t*D t| := abs_sum_le_sum_abs ..
       _ ≤ ∑_t∈T,6*(X:ℝ)*Q*(R+1) := sum_le_sum bound
       _ = (T.card:ℝ)*(6*(X:ℝ)*Q*(R+1)) := by simp
       _ ≤ (Q:ℝ)*(6*(X:ℝ)*Q*(R+1)) := by gcongr
       _ = _ := by ring

#print axioms weighted
#print axioms moment
end ThreeCubesResearch.CubicHarmonicLatticeWeight
