import GreedyCubeTwists

/-! Transfer finitely many coprime prime denominators to the same
unrepresented twist, while increasing its prime-factor count by at most
41 per step. -/
noncomputable section
namespace ThreeCubesResearch.FiniteCommonTwistDescent
open Finset SumOfThreeCubes GreedyCubeTwists
open scoped Classical

def Supply (n : ℤ) (Y B : ℕ) : Prop :=
  ∀ S : Finset ℕ,S.card≤B → (∀p∈S,p.Prime ∧ Y<p) →
    ∃D : ℕ,0<D ∧ Squarefree D ∧ D<Y^43 ∧ Rep n D ∧
      (∀p : ℕ,p.Prime → p∣D → Y<p) ∧ ∀p∈S,¬p∣D

structure Family (n : ℤ) (Y h q : ℕ) (P : Finset ℕ) : Prop where
  count : P.card=h
  pos : 0<q
  free : Squarefree q
  size : q≤Y^(42*h)
  factors : q.primeFactors.card≤41*h
  rough : ∀l∈q.primeFactors,Y<l ∧ l<Y^43
  absent : ¬Rep n q
  primes : ∀p∈P,p.Prime ∧ Y<p ∧ p<Y^43 ∧ q.Coprime p ∧ Rep n (p*q)

theorem first {n : ℤ} {q D : ℕ} (no : ¬Rep n q) (dp : 0<D) (rep : Rep n D) :
    ∃p b : ℕ,p.Prime ∧ 0<b ∧ p*b∣D ∧ ¬Rep n (q*b) ∧ Rep n (p*(q*b)) := by
  let test (d : ℕ) := d∣D ∧ Rep n (q*d)
  have ex : ∃d,test d := ⟨D,dvd_refl _,scale (dvd_mul_left D q) rep⟩
  let d := Nat.find ex
  obtain ⟨dv,r⟩ : test d := Nat.find_spec ex
  have one : d≠1 := fun e => no (by simpa [e] using r)
  let p := d.minFac
  have pr : p.Prime := Nat.minFac_prime one
  obtain ⟨b,e⟩ := Nat.minFac_dvd d
  change d=p*b at e
  have pos : 0<b := by
    by_contra! le
    have dd : d=0 := by rw [e,Nat.eq_zero_of_le_zero le,mul_zero]
    exact dp.ne' (by simpa [dd] using dv)
  have small : b<d := by
    rw [e]
    simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt pos
  refine ⟨p,b,pr,pos,e ▸ dv,?_,?_⟩
  · intro lower
    exact Nat.find_min ex small ⟨(e ▸ dvd_mul_left b p).trans dv,lower⟩
  · simpa only [e,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using r

theorem construct {n : ℤ} (no : ¬IsSumOfThreeCubes n) {Y H : ℕ} (yp : 1<Y)
    (supply : Supply n Y (42*H)) : ∀ h : ℕ,h≤H → ∃q P,Family n Y h q P := by
  intro h
  induction h with
  | zero =>
    intro _
    refine ⟨1,∅,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp_all [GreedyCubeTwists.Rep]
  | succ h ih =>
    intro le
    obtain ⟨q,P,fam⟩ := ih (by omega)
    let S := P∪q.primeFactors
    have sc : S.card≤42*H := (card_union_le ..).trans (by
      have fc := fam.factors
      rw [fam.count]
      omega)
    have good (l) (hl : l∈S) : l.Prime ∧ Y<l := by
      rcases mem_union.mp hl with p|q
      · exact ⟨(fam.primes l p).1,(fam.primes l p).2.1⟩
      · exact ⟨(Nat.mem_primeFactors.mp q).1,(fam.rough l q).1⟩
    obtain ⟨D,dp,ds,dhigh,repr,rough,avoid⟩ := supply S sc good
    obtain ⟨p,b,pr,bp,dv,absent,upper⟩ := first fam.absent dp repr
    have pd : p∣D := (dvd_mul_right p b).trans dv
    have bd : b∣D := (dvd_mul_left b p).trans dv
    have fresh : p∉P := fun mem => avoid p (mem_union_left _ mem) pd
    have pl : Y<p := rough p pr pd
    have ph : p<Y^43 := (Nat.le_of_dvd dp pd).trans_lt dhigh
    have qp : q.Coprime p := (pr.coprime_iff_not_dvd.mpr (fun dd => avoid p
      (mem_union_right _ (pr.mem_primeFactors dd fam.pos.ne')) pd)).symm
    have qb : q.Coprime b := Nat.coprime_of_dvd fun l lp lq lb =>
      avoid l (mem_union_right _ (lp.mem_primeFactors lq fam.pos.ne')) (lb.trans bd)
    have bs := ds.squarefree_of_dvd bd
    have pcop : p.Coprime b := Nat.coprime_of_squarefree_mul (ds.squarefree_of_dvd dv)
    have y0 : 0<Y := by omega
    have bh : b≤Y^42 := by
      apply (Nat.mul_le_mul_left_iff y0).mp
      calc Y*b≤p*b := Nat.mul_le_mul_right _ pl.le
           _ ≤ D := Nat.le_of_dvd dp dv
           _ ≤ Y*Y^42 := by simpa [pow_succ Y 42,Nat.mul_comm] using dhigh.le
    have bc : b.primeFactors.card≤41 := by
      by_contra! many
      have py : Y^42≤Y^b.primeFactors.card := Nat.pow_le_pow_right y0 (by omega)
      have prod : Y^b.primeFactors.card≤∏l∈b.primeFactors,l := by
        rw [←prod_const]
        exact prod_le_prod' fun l hl => (rough _ (Nat.mem_primeFactors.mp hl).1
          ((Nat.mem_primeFactors.mp hl).2.1.trans bd)).le
      rw [Nat.prod_primeFactors_of_squarefree bs] at prod
      have dh : Y*Y^42≤D := (Nat.mul_le_mul pl.le (py.trans prod)).trans (Nat.le_of_dvd dp dv)
      exact (not_le.mpr dhigh) (by simpa [pow_succ Y 42,Nat.mul_comm] using dh)
    refine ⟨q*b,insert p P,?_,Nat.mul_pos fam.pos bp,(Nat.squarefree_mul qb).mpr ⟨fam.free,bs⟩,?_,?_,?_,absent,?_⟩
    · rw [card_insert_of_notMem fresh,fam.count]
    · calc q*b≤Y^(42*h)*Y^42 := Nat.mul_le_mul fam.size bh
           _ = _ := by rw [←pow_add,Nat.mul_succ]
    · rw [Nat.primeFactors_mul fam.pos.ne' bp.ne']
      exact (card_union_le ..).trans (by have a := fam.factors;omega)
    · intro l hl
      rw [Nat.primeFactors_mul fam.pos.ne' bp.ne'] at hl
      rcases mem_union.mp hl with hl|hl
      · exact fam.rough l hl
      · obtain ⟨lp,lb,_⟩ := Nat.mem_primeFactors.mp hl
        exact ⟨rough l lp (lb.trans bd),(Nat.le_of_dvd dp (lb.trans bd)).trans_lt dhigh⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact ⟨pr,pl,ph,qp.mul_left pcop.symm,upper⟩
      · obtain ⟨lp,lo,hi,lq,rep⟩ := fam.primes l hl
        have lb : b.Coprime l := (lp.coprime_iff_not_dvd.mpr fun ld =>
          avoid l (mem_union_left _ hl) (ld.trans bd)).symm
        refine ⟨lp,lo,hi,lq.mul_left lb,scale ?_ rep⟩
        exact Nat.mul_dvd_mul_left l (dvd_mul_right q b)

#print axioms construct
end ThreeCubesResearch.FiniteCommonTwistDescent
