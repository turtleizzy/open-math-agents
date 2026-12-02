import SquarefreeCubicParabolicGrid
import CubicClusterParabolicSize
import CubicClusterSieve

/-! Simultaneous squarefree, pairwise coprime values in relatively short
intervals, uniformly in exclusions of arbitrary finite sets of primes. -/
namespace ThreeCubesResearch.CubicClusterSquarefreeValues

open Finset Polynomial PrimeDenominatorForms SquarefreeCubicSector SquarefreeCubicSeparation
  CubicClusterRows CubicClusterSieve

private theorem primitive {a b c d x y : ℤ} (sq : Squarefree (form a b c d x y).natAbs) :
    IsCoprime x y := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp px py
  obtain ⟨u,hu⟩ := Int.natCast_dvd.mpr px
  obtain ⟨v,hv⟩ := Int.natCast_dvd.mpr py
  have div : (p:ℤ)^2∣form a b c d x y := by
    refine ⟨p*form a b c d u v,?_⟩
    rw [hu,hv]
    unfold form;ring
  apply Nat.squarefree_iff_prime_squarefree.mp sq p hp
  rw [←pow_two]
  exact Int.natCast_dvd.mp (by exact_mod_cast div : ((p^2:ℕ):ℤ)∣form a b c d x y)

private theorem local_values {h : ℕ} (F : Fin h → Cubic)
    (localUnit : ∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬(p:ℤ)∣(∏ i, poly (F i)).eval z)
    (p : ℕ) (hp : p.Prime) :
    ∃ u v : ℕ, ∀ i, ¬(p:ℤ)∣evaluate (F i) u v := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z,non⟩ := localUnit p hp
  let u := (z:ZMod p).val
  refine ⟨u,1,fun i hi => non ?_⟩
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hi
  have eqn : (evaluate (F i) z 1:ZMod p)=(evaluate (F i) (u:ℤ) (1:ℕ):ZMod p) := by
    simp [evaluate,form,Int.cast_add,Int.cast_mul,Int.cast_pow,u]
  have di : (p:ℤ)∣(poly (F i)).eval z := by
    rw [eval_poly]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    exact eqn.trans zero
  rw [eval_prod]
  exact di.trans (dvd_prod_of_mem _ (mem_univ i))

theorem values {a b c d : ℤ} (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (h : ℕ) :
    ∃ C : ℤ, 0<C ∧ ∀ M : ℕ, 0<M → ∀ H : ℤ, ∃ x y : Fin h → ℤ,
      let D := fun i => form a b c d (x i) (y i)
      (∀ i, IsCoprime (x i) (y i) ∧ IsCoprime (M:ℤ) (D i) ∧ max H 1 < |D i| ∧ Squarefree (D i).natAbs) ∧
      (Pairwise fun i j => IsCoprime (D i) (D j)) ∧ ∀ i j, abs (|D i|-|D j|)^3≤C*|D i|^2 := by
  classical
  cases h with
  | zero =>
    refine ⟨1,by decide,fun _ _ _ => ⟨Fin.elim0,Fin.elim0,?_,?_,?_⟩⟩
    all_goals intro i; exact i.elim0
  | succ k =>
    obtain ⟨r,s,t,inj,side,localUnit⟩ := CubicClusterSieve.choose_rows (b:=b) (c:=c) ha hc (k+1)
    let F (i : Fin (k+1)) := row a b c d r s (t i)
    have nf := CubicGapOrbit.of_irreducible ha irr
    have lead' (i) : F i 0≠0 := (lead ..).trans_ne ha
    obtain ⟨C,N,cp,np,width⟩ := CubicClusterParabolicSize.cluster F ha (fun _ => lead ..) (fun _ => second ..)
    obtain ⟨R,rp,bound⟩ := common_bound F lead'
      (fun i _ ne => coprime_rows ha nf (side i) (inj.ne ne))
    refine ⟨C,cp,?_⟩
    intro M mp H
    let L := M+R+N.natAbs+8*(max H 1).natAbs+10
    obtain ⟨u,v,lv,rect,_,prim,sieved⟩ := SquarefreeCubicParabolicGrid.simultaneous (Nat.zero_lt_succ k)
      (fun i => F i 0) (fun i => F i 1) (fun i => F i 2) (fun i => F i 3) lead'
      (fun i => irreducible_row ha nf (side i)) (local_values F localUnit) L
    have rect' : (v:ℤ)^2≤4*(u:ℤ) := by exact_mod_cast rect
    have le' : (8*(max H 1).natAbs+10:ℕ)<v := lt_of_le_of_lt (by dsimp [L];omega) lv
    have bigger : 8*max H 1+10<(v:ℤ) := by
      have e : 8*((max H 1).natAbs:ℤ)+10<(v:ℤ) := by exact_mod_cast le'
      rwa [Int.natCast_natAbs,abs_of_nonneg (show 0 ≤ max H 1 by omega)] at e
    have ny : N≤(v:ℤ) := by
      have le : N.natAbs<v := lt_of_le_of_lt (by dsimp [L];omega) lv
      have v' : |N|<(v:ℤ) := by rw [←Int.natCast_natAbs];exact_mod_cast le
      linarith [le_abs_self N]
    have ux : 2*max H 1<(u:ℤ) := by nlinarith [sq_nonneg ((v:ℤ)-1)]
    have up : 1≤(u:ℤ) := by omega
    have ucube : (u:ℤ)≤(u:ℤ)^3 := by
      have xx := mul_nonneg (show 0≤(u:ℤ) by omega) (show 0≤(u:ℤ)-1 by omega)
      nlinarith [mul_nonneg (sq_nonneg (u:ℤ)) (show 0≤(u:ℤ)-1 by omega)]
    obtain ⟨size,gap⟩ := width u v ny rect'
    let x (i : Fin (k+1)) : ℤ := u+(r+b*t i)*v
    let y (i : Fin (k+1)) : ℤ := (s-3*a*t i)*v
    have identity (i) : evaluate (F i) u v=form a b c d (x i) (y i) := value ..
    change ∀ i, evaluate (F i) u v≠0 ∧ Squarefree (evaluate (F i) u v).natAbs ∧
      ∀p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣evaluate (F i) u v at sieved
    refine ⟨x,y,?_,?_,?_⟩
    · intro i
      have z := (sieved i).2.1
      rw [identity] at z
      refine ⟨primitive z,?_,?_,z⟩
      · simp only [←identity]
        apply Int.isCoprime_iff_nat_coprime.mpr
        apply Nat.coprime_of_dvd
        intro p pp pd dv
        have pm : p≤M := Nat.le_of_dvd mp (by simpa using pd)
        exact (sieved i).2.2 p pp (by dsimp [L];omega) (Int.natCast_dvd.mpr dv)
      · simp only [←identity]
        linarith [size i]
    · intro i j ne
      simp only [←identity]
      apply Int.isCoprime_iff_nat_coprime.mpr
      apply Nat.coprime_of_dvd
      intro p pp di dj
      have fi := Int.natCast_dvd.mpr di
      have fj := Int.natCast_dvd.mpr dj
      have pr := Nat.le_of_dvd rp (bound i j ne u v (Nat.isCoprime_iff_coprime.mpr prim) p fi fj)
      exact (sieved i).2.2 p pp (by dsimp [L];omega) fi
    · intro i j
      simp only [←identity]
      exact gap i j

#print axioms values
end ThreeCubesResearch.CubicClusterSquarefreeValues
