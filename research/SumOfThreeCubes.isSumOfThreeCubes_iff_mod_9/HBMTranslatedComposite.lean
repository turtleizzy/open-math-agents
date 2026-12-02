import HBMTranslatedIncidence
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Units

/-! Stripping a nonprimitive dual frequency at an arbitrary composite
modulus. This leaves a divisor of a nonzero cubic value and a set of at
most g canonical lifts of a root, where g is the removed gcd. -/
namespace ThreeCubesResearch.HBMTranslatedComposite
open Finset PrimeDenominatorForms

theorem canonical {q r : ℕ} {x y : ℤ} (hq : 0<q)
    (onLine : x ≡ (r:ℤ)*y [ZMOD (q:ℤ)]) :
    let g := Int.gcd y (q:ℤ)
    let h := q/g
    let u := x/(g:ℤ)
    let v := y/(g:ℤ)
    0<g ∧ 0<h ∧ q=g*h ∧ x=g*u ∧ y=g*v ∧
      Int.gcd v (h:ℤ)=1 ∧ u ≡ (r:ℤ)*v [ZMOD (h:ℤ)] := by
  let g := Int.gcd y (q:ℤ)
  have gpos : 0<g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hq.ne')
  have gy : (g:ℤ)∣y := Int.gcd_dvd_left ..
  have gq : (g:ℤ)∣(q:ℤ) := Int.gcd_dvd_right ..
  have gx : (g:ℤ)∣x := (onLine.of_dvd gq).dvd_iff.2 (dvd_mul_of_dvd_right gy _)
  let h := q/g
  have gh : q=g*h := (Nat.mul_div_cancel' (by exact_mod_cast gq)).symm
  have ch : (h:ℤ)=(q:ℤ)/(g:ℤ) := Int.natCast_ediv ..
  let u := x/(g:ℤ)
  let v := y/(g:ℤ)
  have gu : x=(g:ℤ)*u := (Int.mul_ediv_cancel' gx).symm
  have gv : y=(g:ℤ)*v := (Int.mul_ediv_cancel' gy).symm
  refine ⟨gpos,by nlinarith [gh],gh,gu,gv,?_,?_⟩
  · rw [ch]
    exact Int.gcd_ediv_gcd_ediv_gcd gpos
  · change u ≡ (r:ℤ)*v [ZMOD (h:ℤ)]
    apply Int.ModEq.mul_left_cancel' (by exact_mod_cast gpos.ne' : (g:ℤ)≠0)
    have qEq : (q:ℤ)=(g:ℤ)*(h:ℤ) := by exact_mod_cast gh
    simpa only [←gu,show (g:ℤ)*((r:ℤ)*v)=(r:ℤ)*y by rw [gv]; ring,←qEq] using onLine

/-- A reduced modulus must divide the value at the divided frequency.
No squarefree or primality condition is used here. -/
theorem reduced_divisor {a b c d : ℤ} {g h r : ℕ} {u v : ℤ}
    (root : ((g*h:ℕ):ℤ)∣form a b c d r 1) (onLine : u ≡ (r:ℤ)*v [ZMOD (h:ℤ)]) :
    h∣(form a b c d u v).natAbs := by
  have hd : (h:ℤ)∣form a b c d r 1 :=
    (show (h:ℤ)∣((g*h:ℕ):ℤ) by push_cast; exact dvd_mul_left _ _).trans root
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 hd
  have he := (ZMod.intCast_eq_intCast_iff ..).2 onLine
  have e : ((form a b c d u v:ℤ):ZMod h)=0 := by
    unfold form at hz ⊢
    push_cast at hz he ⊢
    rw [he]
    linear_combination (v:ZMod h)^3*hz
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 e)

/-- Solutions to the reduced linear congruence have unique class modulo h.
Consequently at most g representatives below gh satisfy it. -/
theorem lift_count {g h : ℕ} {u v : ℤ} (hh : 0<h) (cop : Int.gcd v (h:ℤ)=1)
    (roots : Finset ℕ) (good : ∀ r ∈ roots, r<g*h ∧ u ≡ (r:ℤ)*v [ZMOD (h:ℤ)]) :
    roots.card≤g := by
  have unique {r s : ℕ} (hr : r∈roots) (hs : s∈roots) : r%h=s%h := by
    have same := (good r hr).2.symm.trans (good s hs).2
    have hpos : (0:ℤ)<h := by exact_mod_cast hh
    have eq := Int.ModEq.cancel_right_div_gcd hpos same
    rw [Int.gcd_comm,cop] at eq
    have z : (r:ℤ) ≡ (s:ℤ) [ZMOD (h:ℤ)] := by simpa using eq
    exact_mod_cast z
  have bound := Finset.card_le_card_of_injOn (s:=roots) (t:=range g) (fun r => r/h) (by
    intro r hr
    exact mem_range.2 ((Nat.div_lt_iff_lt_mul hh).2 (good r hr).1)) (by
    intro r hr s hs eq
    have e := unique hr hs
    dsimp at eq
    calc
      r = h*(r/h)+r%h := (Nat.div_add_mod r h).symm
      _ = h*(s/h)+s%h := by rw [eq,e]
      _ = s := Nat.div_add_mod s h)
  simpa using bound
/-- After fixing the common frequency divisor g and divided vector (u,v),
the number of arbitrary composite root labels is at most g times the divisor
count of |F(u,v)|. The proof counts all lifts, including repeated primes. -/
theorem fixed_g_labels {a b c d u v : ℤ} {g : ℕ}
    (nz : form a b c d u v≠0) (lines : Finset (ℕ×ℕ))
    (good : ∀ L ∈ lines, 0<L.1/g ∧ L.1=g*(L.1/g) ∧ L.2<L.1 ∧
      (L.1:ℤ)∣form a b c d L.2 1 ∧ Int.gcd v ((L.1/g:ℕ):ℤ)=1 ∧
      u ≡ (L.2:ℤ)*v [ZMOD ((L.1/g:ℕ):ℤ)]) :
    lines.card≤g*(form a b c d u v).natAbs.divisors.card := by
  let N := (form a b c d u v).natAbs
  let quot (L : ℕ×ℕ) := L.1/g
  have Nnz : N≠0 := (Int.natAbs_pos.2 nz).ne'
  have inside {i} (hi : i∈lines) : quot i∈N.divisors := by
    obtain ⟨_,eq,_,root,_,onLine⟩ := good i hi
    exact Nat.mem_divisors.2 ⟨reduced_divisor (eq ▸ root) onLine,Nnz⟩
  have fiber (h : ℕ) : (lines.filter (fun i => quot i=h)).card≤g := by
    let s := lines.filter (fun i => quot i=h)
    by_cases empty : s=∅
    · change s.card≤g
      simp [empty]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.2 empty
    have f {j} (hj : j∈s) : j.1=g*h ∧ j.2<g*h ∧
        u ≡ (j.2:ℤ)*v [ZMOD (h:ℤ)] := by
      obtain ⟨jl,je⟩ := mem_filter.1 hj
      change j.1/g=h at je
      obtain ⟨_,eq,lt,_,_,line⟩ := good j jl
      rw [je] at eq line
      exact ⟨eq,eq ▸ lt,line⟩
    have hh : 0<h := (mem_filter.1 hi).2 ▸ (good i (mem_filter.1 hi).1).1
    have cop : Int.gcd v (h:ℤ)=1 := (mem_filter.1 hi).2 ▸ (good i (mem_filter.1 hi).1).2.2.2.2.1
    have inject : Set.InjOn Prod.snd (s:Set (ℕ×ℕ)) := by
      intro j hj k hk eq
      exact Prod.ext ((f hj).1.trans (f hk).1.symm) eq
    have hbound := lift_count hh cop (s.image Prod.snd) (by
      intro r hr
      obtain ⟨j,hj,rfl⟩ := mem_image.1 hr
      exact (f hj).2)
    rwa [card_image_of_injOn inject] at hbound
  calc
    _ = ∑ h ∈ N.divisors,(lines.filter (fun i => quot i=h)).card :=
      card_eq_sum_card_fiberwise (fun _ hi => inside hi)
    _ ≤ ∑ _h ∈ N.divisors,g := sum_le_sum (fun h _ => fiber h)
    _ = _ := by simp [N,mul_comm]

#print axioms fixed_g_labels
#print axioms canonical
#print axioms reduced_divisor
#print axioms lift_count
end ThreeCubesResearch.HBMTranslatedComposite
