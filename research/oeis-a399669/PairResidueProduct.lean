import PairClasses

namespace A399669
namespace ResidueProduct

/-- After the first residue is chosen, the second is forced by the prescribed sum. -/
private abbrev Solutions (M S : ℕ) := {z : ZMod M // IsUnit z ∧ IsUnit ((S:ZMod M)-z)}

private noncomputable def count (M S : ℕ) := Nat.card (Solutions M S)

private lemma count_mul {m n : ℕ} (h : m.Coprime n) (S : ℕ) :
    count (m*n) S=count m S*count n S := by
  let e := ZMod.chineseRemainder h
  let P (z : ZMod m) := IsUnit z ∧ IsUnit ((S:ZMod m)-z)
  let Q (z : ZMod n) := IsUnit z ∧ IsUnit ((S:ZMod n)-z)
  have unit (z : ZMod (m*n)) : IsUnit z ↔ IsUnit (e z).1 ∧ IsUnit (e z).2 :=
    (MulEquiv.isUnit_map e).symm.trans Prod.isUnit_iff
  have he (z : ZMod (m*n)) : (IsUnit z ∧ IsUnit ((S:ZMod (m*n))-z)) ↔ P (e z).1 ∧ Q (e z).2 := by
    rw [unit,unit,map_sub,map_natCast]
    change ((_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ _) ∧ (_ ∧ _)
    tauto
  let iso := (Equiv.subtypeEquiv e.toEquiv he).trans
    (Equiv.subtypeProdEquivProd (p:=P) (q:=Q))
  exact (Nat.card_congr iso).trans (Nat.card_prod _ _)

private def finiteCast (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun x := (x.val:ZMod M)
  invFun z := ⟨z.val,z.val_lt⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma allowed_count (p S : ℕ) [NeZero p] :
    Nat.card {z : ZMod p // z ≠ 0 ∧ z ≠ (S:ZMod p)} = if p ∣ S then p-1 else p-2 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have he : (Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ z ≠ (S:ZMod p))=
      (Finset.univ.erase 0).erase (S:ZMod p) := by ext z;simp [and_comm]
  rw [he]
  by_cases h : p ∣ S
  · have hh := (ZMod.natCast_eq_zero_iff S p).2 h
    simp [hh,h,Finset.card_erase_of_mem,ZMod.card]
  · have hh := (ZMod.natCast_eq_zero_iff S p).not.2 h
    rw [if_neg h,Finset.card_erase_of_mem (by simp [hh]),Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,ZMod.card]
    omega

private lemma count_prime_power {p : ℕ} (hp : p.Prime) (e S : ℕ) :
    count (p^(e+1)) S=p^e*(if p ∣ S then p-1 else p-2) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let M := p^e*p
  let : NeZero M := ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero⟩
  have hd : p ∣ M := dvd_mul_left ..
  let red := ZMod.castHom hd (ZMod p)
  have unit (z : ZMod M) : IsUnit z ↔ red z ≠ 0 := by
    rw [←ZMod.natCast_zmod_val z]
    rw [map_natCast,ZMod.isUnit_iff_coprime,ne_eq,ZMod.natCast_eq_zero_iff]
    change z.val.Coprime (p^e*p) ↔ ¬p ∣ z.val
    rw [←pow_succ,Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm,hp.coprime_iff_not_dvd]
  let E : Fin (p^e) × ZMod p ≃ ZMod M := ((Equiv.refl _).prodCongr (finiteCast p).symm).trans
    (finProdFinEquiv.trans (finiteCast M))
  have er (x : Fin (p^e) × ZMod p) : red (E x)=x.2 := by
    change red (((x.2.val + p * x.1.val : ℕ):ZMod M))=x.2
    simp
  let good (z : ZMod p) := z ≠ 0 ∧ z ≠ (S:ZMod p)
  have hh (x : Fin (p^e) × ZMod p) :
      good x.2 ↔ IsUnit (E x) ∧ IsUnit ((S:ZMod M)-E x) := by
    rw [unit,unit,map_sub,map_natCast,er,sub_ne_zero]
    exact and_congr_right' ne_comm
  let A : (Fin (p^e) × {z // good z}) ≃ {x : Fin (p^e) × ZMod p // good x.2} :=
    {toFun := fun x => ⟨(x.1,x.2.1),x.2.2⟩
     invFun := fun x => (x.1.1,⟨x.1.2,x.2⟩)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  let F : (Fin (p^e) × {z // good z}) ≃ Solutions M S := A.trans (Equiv.subtypeEquiv E hh)
  rw [pow_succ]
  change Nat.card (Solutions M S)=_
  rw [Nat.card_congr F.symm,Nat.card_prod,Nat.card_fin]
  exact congrArg ((p^e)*·) (allowed_count p S)

private lemma count_one (S : ℕ) : count 1 S=1 := by
  have hu (z : ZMod 1) : IsUnit z := (Subsingleton.elim z 1) ▸ isUnit_one
  let : Nonempty (Solutions 1 S) := ⟨⟨0,hu _,hu _⟩⟩
  exact Nat.card_unique

private lemma natural_pair_mem {m a u v : ℕ} : (u,v)∈pairResidues m a ↔
    u<2*m ∧ v<2*m ∧ u.Coprime (2*m) ∧ v.Coprime (2*m) ∧ u+v ≡ 2*a+2 [MOD 2*m] := by
  change (u,v)∈((Finset.range (2*m) ×ˢ Finset.range (2*m)).filter _) ↔ _
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  tauto

private lemma count_pairs (m a : ℕ) (hm : 0 < m) : (pairResidues m a).card=count (2*m) (2*a+2) := by
  let M := 2*m
  let S := 2*a+2
  let : NeZero M := ⟨by dsimp [M];omega⟩
  have sub {p q : ℕ} (h : p+q ≡ S [MOD M]) : (S:ZMod M)-p=q := by
    have he : (p:ZMod M)+q=S := by simpa using (ZMod.natCast_eq_natCast_iff ..).2 h
    exact sub_eq_iff_eq_add.2 (by rw [←he,add_comm])
  let E : (pairResidues m a) ≃ Solutions M S :=
    {toFun := fun ⟨⟨p,q⟩,h⟩ => by
       refine ⟨p,?_⟩
       obtain ⟨_,_,hp,hq,hs⟩ := natural_pair_mem.1 h
       exact ⟨(ZMod.isUnit_iff_coprime ..).2 hp,(sub hs).symm ▸ (ZMod.isUnit_iff_coprime ..).2 hq⟩
     invFun := fun ⟨z,h⟩ => by
       let w : ZMod M := S-z
       have hz : (z.val:ZMod M)=z := ZMod.natCast_zmod_val z
       have hw : (w.val:ZMod M)=w := ZMod.natCast_zmod_val w
       refine ⟨(z.val,w.val),natural_pair_mem.2 ⟨z.val_lt,w.val_lt,?_,?_,?_⟩⟩
       · exact (ZMod.isUnit_iff_coprime ..).1 (hz.symm ▸ h.1)
       · exact (ZMod.isUnit_iff_coprime ..).1 (hw.symm ▸ h.2)
       · apply (ZMod.natCast_eq_natCast_iff ..).1
         rw [Nat.cast_add,hz,hw]
         dsimp [w,S]
         abel
     left_inv := by
       rintro ⟨⟨p,q⟩,h⟩
       obtain ⟨hp,hq,_,_,hs⟩ := natural_pair_mem.1 h
       apply Subtype.ext
       exact Prod.ext (ZMod.val_natCast_of_lt hp) (by
         change ((S:ZMod M)-p).val=q
         rw [sub hs,ZMod.val_natCast_of_lt hq])
     right_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)}
  exact (Nat.card_eq_finsetCard _).symm.trans (Nat.card_congr E)

private lemma count_congr {M S T : ℕ} (h : S ≡ T [MOD M]) : count M S=count M T := by
  have hh := (ZMod.natCast_eq_natCast_iff ..).2 h
  unfold count Solutions
  rw [hh]

end ResidueProduct
open ResidueProduct

/-- Exact Euler product for the reduced ordered residue pairs. For each prime
power dividing 2m, one residue is forbidden when p divides the required sum,
and two residues are forbidden otherwise. -/
theorem pairResidues_card_euler (m a : ℕ) (hm : 0 < m) :
    (pairResidues m a).card = ∏ p ∈ (2*m).primeFactors,
      p^((2*m).factorization p-1)*(if p ∣ 2*a+2 then p-1 else p-2) := by
  let M := 2*m
  let S := 2*a+2
  have hM : M≠0 := by dsimp [M];omega
  rw [count_pairs m a hm,Nat.multiplicative_factorization (fun d => count d S)
    (fun _ _ h => count_mul h S) (count_one S) hM]
  change (∏ p∈M.primeFactors,count (p^M.factorization p) S)=_
  apply Finset.prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have he : 0<M.factorization p := Finsupp.mem_support_iff.1 hp |> Nat.pos_of_ne_zero
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  change count (p^M.factorization p) S=p^(M.factorization p-1)*(if p ∣ S then p-1 else p-2)
  rw [hk]
  exact count_prime_power pp k S

/-- Extending the modulus by a new prime dividing the lifted target sum
multiplies the number of reduced ordered residue pairs by p−1. -/
theorem pairResidues_card_lift {m a b p : ℕ} (hm : 0 < m) (hp : p.Prime) (hn : ¬p ∣ 2*m)
    (hba : b ≡ a [MOD m]) (hs : p ∣ 2*b+2) :
    (pairResidues (m*p) b).card=(pairResidues m a).card*(p-1) := by
  rw [count_pairs _ _ (Nat.mul_pos hm hp.pos),count_pairs _ _ hm,←Nat.mul_assoc,
    count_mul (hp.coprime_iff_not_dvd.2 hn).symm,count_congr ((hba.mul_left' 2).add_right 2)]
  have h := count_prime_power hp 0 (2*b+2)
  simpa [hs] using congrArg ((count (2*m) (2*a+2))*·) h

/-- The six residue classes modulo 6 give two local counts. -/
theorem pairResidues_card_six (a : ℕ) : (pairResidues 6 a).card=if a%3=2 then 4 else 2 := by
  rw [pairResidues_card_euler 6 a (by decide)]
  change (∏ p∈(12:ℕ).primeFactors,p^((12:ℕ).factorization p-1)*(if p ∣ 2*a+2 then p-1 else p-2))=_
  have hp : (12:ℕ).primeFactors={2,3} := by decide +kernel
  have hf2 : (12:ℕ).factorization 2=2 := by decide +kernel
  have hf3 : (12:ℕ).factorization 3=1 := by decide +kernel
  have h2 : 2 ∣ 2*a+2 := by omega
  rw [hp,Finset.prod_insert (by decide),Finset.prod_singleton,hf2,hf3,if_pos h2]
  by_cases h3 : 3 ∣ 2*a+2
  · rw [if_pos h3,if_pos (by omega)]
    decide
  · rw [if_neg h3,if_neg (by omega)]
    decide

end A399669
#print axioms A399669.pairResidues_card_euler
#print axioms A399669.pairResidues_card_lift
