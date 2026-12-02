import HBMTranslatedHeckePeriodicSublattice

/-! Restricting any periodic generator coefficient to a sublattice
of coprime index divides its finite mean by that index exactly. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeCRTMean
open Finset HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT
  HBMTranslatedHeckePeriodicSublattice HBMTranslatedHeckePeriodicAngularVolume
open scoped Classical

def factors {q m : ℕ} (cop : q.Coprime m) : Grid (q*m)≃Grid q×Grid m :=
  (Equiv.piCongrRight (fun _ => (ZMod.chineseRemainder cop).toEquiv)).trans
    (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ZMod q) (fun _ => ZMod m))

def cut (L : AddSubgroup Vec) {q m : ℕ} (cop : q.Coprime m) (w : Grid q→ℂ) (r : Grid (q*m)) :=
  if (factors cop r).2∈L.map (project m) then w (factors cop r).1 else 0

theorem evaluate (L : AddSubgroup Vec) {q m : ℕ} (cop : q.Coprime m) (index : L.index=m)
    (w : Grid q→ℂ) (z : Vec) : cut L cop w (residue (q*m) z)=(if z∈L then w (residue q z) else 0) := by
  have pr : factors cop (residue (q*m) z)=(residue q z,project m z) := by
    have pair (i : Fin 3) : ZMod.chineseRemainder cop ((z i:ℤ):ZMod (q*m))=((z i:ZMod q),(z i:ZMod m)) := by rw [map_intCast];rfl
    apply Prod.ext
    · ext i;exact congrArg Prod.fst (pair i)
    · ext i;exact congrArg Prod.snd (pair i)
  unfold cut;rw [pr];simp only [detect L index]

theorem bound (L : AddSubgroup Vec) {q m : ℕ} (cop : q.Coprime m) {w : Grid q→ℂ} (un : ∀ r,‖w r‖≤1) :
    ∀ r,‖cut L cop w r‖≤1 := by
  intro r;unfold cut;split_ifs;exact un _;simp

theorem exact_mean (L : AddSubgroup Vec) {q m : ℕ} [NeZero q] [NeZero m]
    (cop : q.Coprime m) (index : L.index=m) (w : Grid q→ℂ) :
    mean (q*m) (cut L cop w)=mean q w/(m:ℂ) := by
  let S:=L.map (project m)
  let f (p : Grid q×Grid m):= if p.2∈S then w p.1 else 0
  have summ : (∑ r,cut L cop w r)=∑ p,f p := (factors cop).sum_comp f
  have card : Nat.card S=m^2 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne m))
    ((size L index).trans (by ring))
  have each (a : Grid q) : (∑ r : Grid m,f (a,r))=(m:ℂ)^2*w a := by
    have eq : (∑ r : Grid m,f (a,r))=∑ r ∈ Finset.univ.filter (fun r : Grid m => r∈S),w a := by
      rw [Finset.sum_filter]
    rw [eq,Finset.sum_const,nsmul_eq_mul]
    have c : (Finset.univ.filter (fun r : Grid m => r∈S)).card=Nat.card S := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [c,card];push_cast;ring
  rw [mean,summ,Fintype.sum_prod_type];simp_rw [each]
  rw [←Finset.mul_sum,mean];push_cast
  have q0 : (q:ℂ)≠0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have m0 : (m:ℂ)≠0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  field_simp

#print axioms exact_mean
end ThreeCubesResearch.HBMTranslatedHeckeCRTMean
