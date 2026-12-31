import Dec30LGEven

/-! Four times the gradient lattice of a halved row is the original gradient lattice at four times the modulus. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

variable {C₀ : ℤ} {R₀ W₀ V₀ : ℕ}

variable {P₀ : Vec} {d₀ q₀ B₀ m₀ : ℤ}


variable {F₀ : ℕ → Vec}


theorem HalfRow.iff (a : HalfRow T F₀) (p : 0 < q) :
    On T (q*4) ((4:ℤ) • V) ↔ On F₀ q V := by
  unfold On Seven.parallel
  rw [a q p]
  simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
    show (q:ℤ)*4=4*q by ring]
  constructor
  · rintro ⟨w,u,y⟩
    refine ⟨fun z => w (by simp [z]),u,fun i => ?_⟩
    apply (mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)).mp
    rw [show (4:ℤ)*(V i-u*F₀ q i^2)=4*V i-u*(2*F₀ q i)^2 by ring]
    exact y i
  rintro ⟨w,u,y⟩
  refine ⟨smul_ne_zero (by decide) w,u,fun i => ?_⟩
  rw [show 4*V i-u*(2*F₀ q i)^2=4*(V i-u*F₀ q i^2) by ring]
  exact mul_dvd_mul_left _ (y i)

theorem HalfRow.split (a : HalfRow T F₀) (p : 0 < q) (v : On T (q*4) V) :
    ∃ U, V=(4:ℤ) • U ∧ On F₀ q U := by
  have d (i : Fin 3) : (4:ℤ) ∣ V i := by
    obtain ⟨_,c,h⟩ := v
    have t := h i
    rw [a q p,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at t
    have g := dvd_trans (dvd_mul_left 4 (q:ℤ)) t
    have u : (4:ℤ) ∣ c*(2*F₀ q i)^2 := ⟨c*F₀ q i^2,by ring⟩
    simpa using dvd_add g u
  choose U w using d
  have z : V=(4:ℤ) • U := funext w
  refine ⟨U,z,(a.iff p).mp ?_⟩
  rwa [←z]

theorem HalfRow.least (a : HalfRow T F₀) (p : 0 < q) (v : Least F₀ q V) :
    Least T (q*4) ((4:ℤ) • V) := by
  refine ⟨(a.iff p).mpr v.onLine,fun W w => ?_⟩
  obtain ⟨U,rfl,u⟩ := a.split p w
  rw [sc_sz,sc_sz]
  exact mul_le_mul_of_nonneg_left (v.small _ u) (abs_nonneg _)

#print axioms HalfRow.split
#print axioms HalfRow.least

end
end ThreeCubesResearch.LG
