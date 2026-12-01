import Mathlib

namespace A336431

def H (k : ℤ) : ℤ := k*(5*k-3)/2

def Allowed (r : ℤ) := r=1 ∨ r=2 ∨ r=4 ∨ r=5

lemma index_identity {r : ℤ} (hr : Allowed r) (v : ℤ) :
    H (6*v+r) = H r + 3*(30*v^2+(10*r-3)*v) := by
  obtain rfl|rfl|rfl|rfl := hr <;>
    unfold H <;> ring_nf <;> omega

lemma short_root {T : ℕ} (hT : 0<T) (hsm : ∃ u : ℕ, T ∣ 30^u)
    {n r : ℤ} (hn : n % 3 = 1) (hr : Allowed r) :
    ∃ k : ℤ, -(3*T) ≤ k ∧ k ≤ 3*T ∧ k % 6 = r ∧
      H k ≡ n [ZMOD 3*T] := by
  let : NeZero T := ⟨hT.ne'⟩
  let b := 10*r-3
  let f : ZMod T → ZMod T := fun x => 30*x^2+b*x
  have hc : IsCoprime (30:ℤ) b := by rcases hr with rfl|rfl|rfl|rfl <;> norm_num [b]
  obtain ⟨u,hu⟩ := hsm
  have hu' : (T:ℤ) ∣ (30:ℤ)^u := by exact_mod_cast hu
  have h_inj : Function.Injective f := by
    intro x y h
    let z : ℤ := x.val+y.val
    have hc' : IsCoprime (30:ℤ) (30*z+b) := by
      obtain ⟨c,d,hcd⟩ := hc
      exact ⟨c-d*z,d,by linear_combination hcd⟩
    have hunit := (ZMod.coe_int_isUnit_iff_isCoprime (30*z+b) T).2
      ((hc'.pow_left (m:=u)).of_isCoprime_of_dvd_left hu')
    have hunit' : IsUnit ((30:ZMod T)*(x+y)+b) := by simpa [z] using hunit
    obtain ⟨v,hv⟩ := hunit'
    have heq : (x-y)*((30:ZMod T)*(x+y)+b)=0 := by dsimp [f] at h; linear_combination h
    rw [← hv] at heq
    exact sub_eq_zero.mp (by simpa using congrArg (· * (↑v⁻¹ : ZMod T)) heq)
  have hrem : H r % 3=1 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
  have hh : 3 ∣ n-H r := by omega
  obtain ⟨s,hs⟩ := hh
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective h_inj (s:ZMod T)
  let v : ℤ := if 6*(x.val:ℤ)+r ≤ 3*T then (x.val:ℤ) else (x.val:ℤ)-T
  have hcast : (v:ZMod T)=x := by dsimp [v]; split <;> simp
  have hpoly : (30*v^2+b*v) ≡ s [ZMOD T] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa [hcast,f] using hx
  have hr0 : 0≤r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
  have hr6 : r<6 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
  have hvl : (x.val : ℤ) < T := by exact_mod_cast x.val_lt
  have hbounds : -(3*(T:ℤ)) ≤ 6*v+r ∧ 6*v+r ≤ 3*T := by dsimp [v]; split <;> omega
  refine ⟨6*v+r,hbounds.1,hbounds.2,by omega,?_⟩
  rw [index_identity hr]
  have h := (hpoly.mul_left' (c:=3)).add_left (H r)
  simpa [b,show H r+3*s=n by omega] using h
end A336431
