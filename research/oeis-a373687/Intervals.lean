import Mathlib
import FormalConjecturesForMathlib.NumberTheory.PracticalNumbers

namespace A373687

private theorem two_summands_of_density {M L : ℕ} (hM : 0 < M) (P : ℕ → ℕ)
    (h : M < 2 * ((Finset.range (L+1)).image (fun k => P k % M)).card) (n : ℕ) :
    ∃ k ≤ L, ∃ l ≤ L, P k + P l ≡ n [MOD M] := by
  classical
  let : NeZero M := ⟨hM.ne'⟩
  let s := (Finset.range (L+1)).image (fun k => P k % M)
  let t := s.image (fun k : ℕ => (k : ZMod M))
  have hlt (k : ℕ) (hk : k ∈ s) : k < M := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact Nat.mod_lt _ hM
  have hcard : t.card = s.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj heq
    exact (Nat.mod_eq_of_lt (hlt i hi)).symm.trans (((ZMod.natCast_eq_natCast_iff' ..).mp heq).trans (Nat.mod_eq_of_lt (hlt j hj)))
  let u := t.image (fun x => (n : ZMod M) - x)
  have huc : u.card = t.card := Finset.card_image_of_injOn (fun x _ y _ hxy => sub_right_injective hxy)
  have hbound : (t ∪ u).card ≤ M := by simpa [ZMod.card] using Finset.card_le_univ (t ∪ u)
  have hsum := Finset.card_union_add_card_inter t u
  change M < 2 * s.card at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (t ∩ u).card by omega)
  obtain ⟨hx1,hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hx2
  have hlift (w : ZMod M) (hw : w ∈ t) : ∃ k ≤ L, (P k : ZMod M) = w := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨k,by simpa using Finset.mem_range.mp hk, (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_modEq _ _).symm⟩
  obtain ⟨k,hk,hx'⟩ := hlift x hx1
  obtain ⟨l,hl,hy'⟩ := hlift y hy
  refine ⟨k,hk,l,hl,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_add,hx',hy',← hyx,sub_add_cancel]

private theorem penta_height {M k : ℕ} (hk : k ≤ 2*M/3) :
    6*(k*(3*k-1)/2) ≤ 4*M^2 := by
  have h1 : 3*k ≤ 2*M := by omega
  have h2 := Nat.mul_self_le_mul_self h1
  have h3 := Nat.div_mul_le_self (k*(3*k-1)) 2
  have h4 := Nat.mul_le_mul_left k (Nat.sub_le (3*k) 1)
  nlinarith

/-- The dense residue estimate gives representations on an entire quadratic interval. -/
theorem penta_interval {M n : ℕ} (hM : 0 < M) (hn : 4*M^2 < 3*n) (hn' : 3*n ≤ 8*M^2)
    (hpr : ∀ t : ℕ, 0 < t → 3*t ≤ 8*M → Nat.IsPractical (M*t))
    (hden : M < 2*((Finset.range (2*M/3+1)).image (fun k => k*(3*k-1)/2 % M)).card) :
    ∃ p k l : ℕ, 0 < p ∧ Nat.IsPractical p ∧ p + k*(3*k-1)/2 + l*(3*l-1)/2 = n := by
  let P := fun k : ℕ => k*(3*k-1)/2
  obtain ⟨k,hk,l,hl,hcon⟩ := two_summands_of_density hM P hden n
  have hk' : 6*P k ≤ 4*M^2 := penta_height hk
  have hl' : 6*P l ≤ 4*M^2 := penta_height hl
  have hs : P k + P l < n := by omega
  obtain ⟨t,ht⟩ := hcon.dvd'
  have hpos : 0 < t := by by_contra! hz; simp [show t=0 by omega] at ht; omega
  have hnum : M*t + P k + P l = n := by omega
  have hprod : M*(3*t) ≤ M*(8*M) := by nlinarith [show M*t ≤ n by omega]
  have hsize := Nat.le_of_mul_le_mul_left hprod hM
  exact ⟨M*t,k,l,Nat.mul_pos hM hpos,hpr t hpos hsize,hnum⟩

end A373687
