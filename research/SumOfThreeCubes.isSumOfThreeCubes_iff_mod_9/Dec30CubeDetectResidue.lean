import Dec30CubeDetectSeparate
import Mathlib.FieldTheory.Finite.GaloisField

/-! Roots of binomials of order dividing p minus one in a field of characteristic p. -/
namespace ThreeCubesResearch.CubeDetect

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [Field S] [CharP S p]

theorem prime_root {x : S} {d : ℕ} (u : d ∣ p-1) (h : x^d=1) :
    ∃ k : ℕ, (k:S)=x := by
  have w := hp.out.one_lt
  let : NeZero (p-1) := ⟨by omega⟩
  let i : ZMod p →+* S := ZMod.castHom (dvd_refl p) S
  obtain ⟨g,v⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at v
  have l : IsPrimitiveRoot (g:ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (v ▸ IsPrimitiveRoot.orderOf g)
  have e : x^(p-1)=1 := by obtain ⟨j,b⟩ := u; rw [b,pow_mul,h,one_pow]
  obtain ⟨a,_,f⟩ := (l.map_of_injective i.injective).eq_pow_of_pow_eq_one e
  exact ⟨((g:ZMod p)^a).val,by rw [←f,←map_pow,←map_natCast i,ZMod.natCast_zmod_val]⟩

theorem all_roots {x : S} {d : ℕ} (u : d ∣ p-1) {m : ℤ}
    (h : x^d=m) (t : (m:ZMod p)≠0) (e : ∃ b : ZMod p, b^d=m) :
    x≠0 ∧ ∃ k : ℕ, (k:S)=x := by
  let i : ZMod p →+* S := ZMod.castHom (dvd_refl p) S
  have mn : (m:S)≠0 := by simpa using (map_ne_zero_iff i i.injective).mpr t
  obtain ⟨b,v⟩ := e
  have w : (b.val:S)^d=m := by
    rw [←map_natCast i,←map_pow,ZMod.natCast_zmod_val,v,map_intCast]
  have dp : 0< d := Nat.pos_of_dvd_of_pos u (Nat.sub_pos_of_lt hp.out.one_lt)
  refine ⟨fun z => mn (by rw [←h,z,zero_pow dp.ne']),?_⟩
  have bn : (b.val:S)≠0 := fun z => mn (by rw [←w,z,zero_pow dp.ne'])
  obtain ⟨k,a⟩ := prime_root (p:=p) (x:=x/b.val) u (by rw [div_pow,h,w,div_self mn])
  exact ⟨k*b.val,by rw [Nat.cast_mul,a,div_mul_cancel₀ _ bn]⟩

#print axioms prime_root
#print axioms all_roots

end ThreeCubesResearch.CubeDetect
