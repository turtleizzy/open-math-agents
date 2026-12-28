import Dec28XSFar
import Dec28XSDifferences

/-! Progressions of third coordinates giving nearly affine dyadic squares. -/
namespace ThreeCubesResearch.XS
namespace Branch

variable {n z s q u b : ℤ}

theorem start (hn : n%2=1) {r : ℕ} (hs : s=(2:ℤ)^r) (hb : 2*b=s) :
    ∃ z u : ℤ, 0 ≤ z ∧ z<8*s ∧ z%2=1 ∧ 8 ∣ u-3 ∧ n=2*b^3+s*u+z^3 := by
  let v := n-2*b^3-3*s
  have hp : 0 < s := hs.symm ▸ pow_pos (by decide) _
  have he : v%2=1 := by dsimp only [v]; omega
  obtain ⟨t,ht⟩ := CubicReturn.Line.cube_regular 2 1 v 1 (by decide)
    (by norm_num; omega) (r+3)
  have eq : (2:ℤ)^(r+3)=8*s := by rw [hs,pow_add]; ring
  norm_num at ht
  rw [eq] at ht
  let z := t%(8*s)
  have d : 8*s ∣ z^3-v :=
    (((Int.mod_modEq t (8*s)).pow 3).sub (Int.ModEq.refl v)).dvd_iff.mpr ht
  obtain ⟨a,ha⟩ := d
  have hz : z%2=1 := by
    by_contra h
    have hd : (2:ℤ)∣z^3 := dvd_pow (by omega) (by decide)
    have : v=z^3-8*(s*a) := by linear_combination -ha
    omega
  exact ⟨z,3-8*a,Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity),
    hz,by omega,by dsimp only [v] at ha; linear_combination -ha⟩

def bump (z s q : ℤ) (i : ℕ) : ℤ := z + 2*q*s*i
def next (z s q u : ℤ) (i : ℕ) : ℤ :=
  u-6*z^2*q*i-12*z*q^2*s*i^2-8*q^3*s^2*i^3

theorem next_eq (eq : n=2*b^3+s*u+z^3) (q : ℤ) (i : ℕ) :
    n=2*b^3+s*next z s q u i+(bump z s q i)^3 := by
  unfold next bump
  linear_combination eq

theorem next_branch (hu : 8 ∣ u-3) (hq : 4 ∣ q) (z s : ℤ) (i : ℕ) :
    8 ∣ next z s q u i-3 := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨v,rfl⟩ := hq
  unfold next
  exact ⟨a-3*z^2*v*i-24*z*v^2*s*i^2-64*v^3*s^2*i^3,by linear_combination ha⟩

theorem next_affine {m : ℕ} (hs : q^m ∣ q^2*s) (z u : ℤ) (i : ℕ) :
    4*q^m ∣ next z s q u i-(u-6*z^2*q*i) := by
  obtain ⟨v,hv⟩ := hs
  unfold next
  exact ⟨-3*z*v*i^2-2*q*s*v*i^3,
    by linear_combination (-12*z*i^2-8*q*s*i^3)*hv⟩

theorem progression {m L j : ℕ} (hq : q=(2:ℤ)^L) (hL : 2 ≤ L)
    (hs : q^m ∣ q^2*s) (hj : (2:ℤ)^(j+1)=4*q^m) (jl : 2 ≤ j) (hu : 8 ∣ u-3)
    (zo : z%2=1) :
    ∃ d : ∀ i : ℕ, Root (next z s q u i),
      Differences.Sharp (q^m) (Differences.D m (fun i => (d i).val j) 0) := by
  subst q
  have h4 : (4:ℤ) ∣ 2^L := pow_dvd_pow (2:ℤ) hL
  let d := fun i => Classical.choice (exists_root (next_branch hu h4 z s i))
  refine ⟨d,?_⟩
  apply Differences.square_differences _ hL (fun i => (d i).branch _ jl) (-(z^2))
    (by have h : z^2%2=1 := by rw [sq,Int.mul_emod,zo]; decide
        omega) _ m le_rfl
  intro i
  let q := (2:ℤ)^L
  rw [←hj]
  apply Int.prime_two.pow_dvd_of_dvd_mul_left (j+1) (by decide : ¬(2:ℤ)∣3)
  rw [hj]
  have aff (k : ℕ) : 4*q^m ∣ 3*(d k).val j^2 - (u-6*z^2*q*k) := by
    have de := (d k).solves j jl
    rw [hj] at de
    simpa only [sub_add_sub_cancel] using dvd_add de (next_affine hs z u k)
  obtain ⟨v,hv⟩ := aff (i+1)
  obtain ⟨a,ha⟩ := aff i
  push_cast at hv
  exact ⟨v-a,by dsimp only [q] at hv ha; linear_combination hv-ha⟩

#print axioms progression
end Branch
end ThreeCubesResearch.XS
