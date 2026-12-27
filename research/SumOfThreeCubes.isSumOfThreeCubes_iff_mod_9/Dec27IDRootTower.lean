import Dec27IDRepel
import Dec27IDLift

/-! The two-dimensional inverse system consists of lifted cubic roots
with one independent congruence prescribed on the numerator. -/

namespace ThreeCubesResearch.ID
open GUCone.Approx

variable {n b : ℤ} {m R P Q : ℕ}

def RootsLive (n b : ℤ) (m R P Q : ℕ) : Prop :=
  ∀ i j : ℕ, ∃ S : ℤ, S ≡ b [ZMOD (m:ℤ)] ∧ S^3 ≡ n [ZMOD (R:ℤ)*P^i*Q^j]

def rootSet (n b : ℤ) (m R P Q i j : ℕ) : Set ℝ :=
  {x | ∃ S : ℤ, S ≡ b [ZMOD (m:ℤ)] ∧ S^3 ≡ n [ZMOD (R:ℤ)*P^i*Q^j] ∧
    x=(S:ℝ)/(m*(R*P^i*Q^j))}

theorem RootsLive.tower (h : RootsLive n b m R P Q) (hn : ¬ ∃ y : ℤ, y^3=n)
    (hb : Bases P Q) (hm : 0<m) (hR : 0<R) : Tower P Q (rootSet n b m R P Q) := by
  have hp : 0<P := zero_lt_one.trans hb.pgt
  have hq : 0<Q := zero_lt_one.trans hb.qgt
  constructor
  · intro i j
    obtain ⟨S,h1,h2⟩ := h i j
    exact ⟨_,S,h1,h2,rfl⟩
  · rintro i j _ ⟨S,h1,h2,rfl⟩ z
    let A := (R:ℤ)*P^i*Q^j
    let T := S+z*m*A
    have hT : T ≡ S [ZMOD (m:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-z*A,by unfold T;ring⟩
    have hA : T ≡ S [ZMOD A] := Int.modEq_iff_dvd.mpr ⟨-z*m,by unfold T;ring⟩
    refine ⟨T,hT.trans h1,(hA.pow 3).trans h2,?_⟩
    unfold T A
    push_cast
    field_simp
  · rintro i j _ ⟨S,h1,h2,rfl⟩
    refine ⟨S,h1,h2.of_dvd ⟨P,by rw [pow_succ];ring⟩,?_⟩
    rw [pow_succ (P:ℝ)]
    field_simp
  · rintro i j _ ⟨S,h1,h2,rfl⟩
    refine ⟨S,h1,h2.of_dvd ⟨Q,by rw [pow_succ];ring⟩,?_⟩
    rw [pow_succ (Q:ℝ)]
    field_simp
  intro a ha C
  obtain ⟨N,hN⟩ := cubic_apart hn hb hm hR ha C
  refine ⟨N,?_⟩
  rintro i j hi hj _ ⟨S,_,hs,rfl⟩
  exact hN i j hi hj S hs

theorem RootsLive.dense (h : RootsLive n b m R P Q) (hn : ¬ ∃ y : ℤ, y^3=n)
    (hb : Bases P Q) (hm : 0<m) (hR : 0<R) (N : ℕ) {u v : ℝ} (hu : u<v) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ ∃ S : ℤ, S ≡ b [ZMOD (m:ℤ)] ∧
      S^3 ≡ n [ZMOD (R:ℤ)*P^i*Q^j] ∧
      u < (S:ℝ)/(P^i*Q^j) ∧ (S:ℝ)/(P^i*Q^j) < v := by
  have hm' : 0<(m:ℝ)*R := by positivity
  obtain ⟨i,j,hi,hj,_,⟨S,h1,h2,rfl⟩,hlo,hhi⟩ := (h.tower hn hb hm hR).hits hb
    (div_lt_div_of_pos_right hu hm') N
  have he : (S:ℝ)/(m*(R*P^i*Q^j)) = (S:ℝ)/(P^i*Q^j)/(m*R) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he] at hlo hhi
  exact ⟨i,j,hi,hj,S,h1,h2,(div_lt_div_iff_of_pos_right hm').mp hlo,
    (div_lt_div_iff_of_pos_right hm').mp hhi⟩

#print axioms RootsLive.dense
end ThreeCubesResearch.ID
