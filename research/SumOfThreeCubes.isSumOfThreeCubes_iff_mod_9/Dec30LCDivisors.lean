import Dec30LCFace

/-! An explicit family of finite samples almost invariant under every fixed eligible prime cube. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

open RootBarrier
variable {c d r₀ : ℕ}

open Filter

variable {x y : ℕ}

def samples (L r : ℕ) := L.divisors.image fun x => x^3*r

def lost (p : ℕ) (A : Finset ℕ) :=
  A \ A.image (fun x => p^3*x)

theorem scale_inj (h : 0 < r) : Function.Injective (fun y : ℕ => y^3*r) :=
  fun _ _ e => Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0) (mul_right_cancel₀ h.ne' e)

theorem samples_size (h : 0 < r) : (samples L r).card = L.divisors.card :=
  card_image_of_injOn (scale_inj h).injOn

theorem lost_count (h : 0 < r) (hp : p.Prime) (d : p^k ∣ L) :
    k*(lost p (samples L r)).card ≤ (samples L r).card := by
  have s : lost p (samples L r) ⊆ (face L p).image (fun x => x^3*r) := by
    intro z i
    obtain ⟨u,t⟩ := mem_sdiff.mp i
    obtain ⟨x,e,rfl⟩ := mem_image.mp u
    apply mem_image_of_mem
    refine mem_filter.mpr ⟨e,?_⟩
    rintro ⟨y,rfl⟩
    obtain ⟨d,l⟩ := Nat.mem_divisors.mp e
    have m : y ∈ L.divisors := Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans d,l⟩
    exact t (mem_image.mpr ⟨y^3*r,mem_image_of_mem _ m,by rw [mul_pow,mul_assoc]⟩)
  rw [samples_size h]
  exact (Nat.mul_le_mul_left _ ((card_le_card s).trans card_image_le)).trans (face_count hp d)

def build (n : ℤ) (i : ℕ) := (∏ p ∈ (Finset.range (i+1)).filter (Eligible n), p)^i

theorem build_eligible (n : ℤ) (i : ℕ) : Eligible n (build n i) := by
  have u : Eligible n (∏ p ∈ (Finset.range (i+1)).filter (Eligible n), p) :=
    ⟨prod_pos fun _ t => (mem_filter.mp t).2.pos,
      Nat.Coprime.prod_left fun _ t => (mem_filter.mp t).2.good⟩
  exact ⟨pow_pos u.pos _,u.good.pow_left _⟩

theorem build_divides (e : Eligible n p) (s : p ≤ i) : p^i ∣ build n i :=
  pow_dvd_pow_of_dvd (dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩)) _

theorem samples_ok (e : Eligible n L) (a : Eligible n r)
    (i : q ∈ samples L r) : Eligible n q ∧ r ≤ q := by
  obtain ⟨x,h,rfl⟩ := mem_image.mp i
  have d := (Nat.mem_divisors.mp h).1
  have y := pow_pos (Nat.pos_of_dvd_of_pos d e.pos) 3
  exact ⟨(Eligible.mul ⟨y,(e.good.of_dvd_left d).pow_left _⟩ a),Nat.le_mul_of_pos_left _ y⟩

#print axioms lost_count
#print axioms build_divides
#print axioms samples_ok

end
end ThreeCubesResearch.LC
