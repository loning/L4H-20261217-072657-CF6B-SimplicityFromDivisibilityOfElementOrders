import MissingMixedOrders

namespace OrderDivisibility

open Subgroup

variable {G S : Type} [Group G] [Group S] [Finite G] [Finite S]

abbrev Primary (G : Type) [Group G] (p : ℕ) :=
  {g : G // g ≠ 1 ∧ p ∣ orderOf g}

theorem order_dvd_504_is_primary {d : ℕ} (h : d ∣ 2 ∨ d ∣ 9 ∨ d ∣ 7) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 9 ∨ d = 7 := by
  have hlt : d < 10 := by
    rcases h with h | h | h
    all_goals
      have hh := Nat.le_of_dvd (by decide) h
      omega
  have table : ∀ d : Fin 10, (d.val ∣ 2 ∨ d.val ∣ 9 ∨ d.val ∣ 7) →
      d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 9 ∨ d.val = 7 := by decide +kernel
  exact table ⟨d,hlt⟩ h

omit [Finite G] [Finite S] in
theorem primary_preserved_504 (f : G ≃ S) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (hspec : ∀ s : S, orderOf s ∣ 2 ∨ orderOf s ∣ 9 ∨ orderOf s ∣ 7)
    (p : ℕ) (hp : p = 3 ∨ p = 7) (g : G) :
    (g ≠ 1 ∧ p ∣ orderOf g) ↔ (f g ≠ 1 ∧ p ∣ orderOf (f g)) := by
  have f1 : f 1 = 1 := by
    let x := f.symm 1
    have h := hf x
    rw [show f x = 1 from f.apply_symm_apply 1, orderOf_one] at h
    exact (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h)) ▸ f.apply_symm_apply 1
  have pg := order_dvd_504_is_primary
    ((hspec (f g)).imp (fun h => (hf g).trans h) (Or.imp (fun h => (hf g).trans h) (fun h => (hf g).trans h)))
  have ps := order_dvd_504_is_primary (hspec (f g))
  constructor
  · intro ⟨hn,hd⟩
    exact ⟨fun he => hn (f.injective (he.trans f1.symm)),hd.trans (hf g)⟩
  · intro ⟨hn,hd⟩
    have hgn : g ≠ 1 := fun he => hn (he.symm ▸ f1)
    have hs1 : orderOf (f g) ≠ 1 := fun he => hn (orderOf_eq_one_iff.mp he)
    have hg1 : orderOf g ≠ 1 := fun he => hgn (orderOf_eq_one_iff.mp he)
    have out := hf g
    refine ⟨hgn,?_⟩
    rcases hp with rfl | rfl <;>
      rcases pg with h | h | h | h | h <;>
      rcases ps with e | e | e | e | e <;>
      simp_all

omit [Finite G] in
theorem mem_of_coprime_quotient_order (N : Subgroup G) [N.Normal] (g : G)
    (h : (orderOf g).Coprime (Nat.card (G ⧸ N))) : g ∈ N := by
  let projection := QuotientGroup.mk' N
  have ha : orderOf (projection g) ∣ orderOf g := orderOf_map_dvd projection g
  have hb : orderOf (projection g) ∣ Nat.card (G ⧸ N) := orderOf_dvd_natCard _
  have hc : orderOf (projection g) ∣ 1 := h.gcd_eq_one ▸ Nat.dvd_gcd ha hb
  exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hc))

private theorem finite_normal_arithmetic :
    ∀ n : Fin 504, n.val ∣ 504 →
      (if 7 ∣ n.val then 216 ≤ n.val else n.val ≡ 1 [MOD 7]) →
      (if 3 ∣ n.val then True else n.val ≡ 1 [MOD 3]) →
      n.val = 1 ∨ n.val = 36 ∨ n.val = 252 := by decide +kernel

theorem simple_order504_of_divisibility (f : G ≃ S)
    (hf : ∀ x : G, orderOf x ∣ orderOf (f x))
    (hcardS : Nat.card S = 504)
    (hspec : ∀ s : S, orderOf s ∣ 2 ∨ orderOf s ∣ 9 ∨ orderOf s ∣ 7)
    (hthree : Nat.card (Primary S 3) = 224)
    (hseven : Nat.card (Primary S 7) = 216) :
    IsSimpleGroup G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : Nat.card G = 504 := (Nat.card_congr f).trans hcardS
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  have spectrum (g : G) := order_dvd_504_is_primary
    ((hspec (f g)).imp (fun h => (hf g).trans h) (Or.imp (fun h => (hf g).trans h) (fun h => (hf g).trans h)))
  have count3 : Nat.card (Primary G 3) = 224 :=
    (Nat.card_congr (f.subtypeEquiv (primary_preserved_504 f hf hspec 3 (Or.inl rfl)))).trans hthree
  have count7 : Nat.card (Primary G 7) = 216 :=
    (Nat.card_congr (f.subtypeEquiv (primary_preserved_504 f hf hspec 7 (Or.inr rfl)))).trans hseven
  have sevenOrder (g : Primary G 7) : orderOf g.val = 7 := by
    obtain ⟨_, hd⟩ := g.property
    rcases spectrum g.val with h | h | h | h | h <;> rw [h] at hd ⊢
    all_goals exact False.elim ((by decide : ¬ _ ∣ _) hd)
  have threeOrder (g : Primary G 3) : orderOf g.val = 3 ∨ orderOf g.val = 9 := by
    obtain ⟨_, hd⟩ := g.property
    rcases spectrum g.val with h | h | h | h | h <;> rw [h] at hd ⊢ <;> first | decide | exact False.elim ((by decide : ¬ _ ∣ _) hd)
  refine ⟨fun N hNormal => ?_⟩
  let : N.Normal := hNormal
  by_cases htop : N = ⊤
  · exact Or.inr htop
  left
  have hdvd : Nat.card N ∣ 504 := hcard ▸ N.card_subgroup_dvd_card
  have hlt : Nat.card N < 504 := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd)
    intro h
    exact htop ((Subgroup.card_eq_iff_eq_top N).mp (h.trans hcard.symm))
  have count_le (p : ℕ) (hmem : ∀ g : Primary G p, (g : G) ∈ N) :
      Nat.card (Primary G p) ≤ Nat.card N :=
    Nat.card_le_card_of_injective (fun g : Primary G p => (⟨g.val,hmem g⟩ : N))
      (fun _ _ e => Subtype.ext (congrArg (fun x : N => x.val) e))
  have congruence (q : ℕ) [fq : Fact q.Prime] (hqd : q ∣ Nat.card G) (hn : ¬ q ∣ Nat.card N) :
      Nat.card N ≡ 1 [MOD q] := by
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' q hqd
    apply normal_subgroup_modEq_one f hf N hn _ z hz
    intro p hp hpd s h
    have hpq : p ≠ q := fun e => hn (e ▸ hpd)
    have ha : p ∣ orderOf s := h ▸ dvd_mul_right p q
    have hb : q ∣ orderOf s := h ▸ dvd_mul_left q p
    have t (r : ℕ) (hr : r.Prime) (n : ℕ) (hd : orderOf s ∣ r ^ n) : False := by
      have e₁ := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (ha.trans hd))
      have e₂ := (Nat.prime_dvd_prime_iff_eq fq.out hr).mp (fq.out.dvd_of_dvd_pow (hb.trans hd))
      exact hpq (e₁.trans e₂.symm)
    rcases hspec s with h2 | h9 | h7
    · exact t 2 Nat.prime_two 1 (by simpa using h2)
    · exact t 3 (by decide) 2 h9
    · exact t 7 (by decide) 1 (by simpa using h7)
  have c7 : if 7 ∣ Nat.card N then 216 ≤ Nat.card N else Nat.card N ≡ 1 [MOD 7] := by
    by_cases h : 7 ∣ Nat.card N
    · simp only [ite_eq_left h, ← count7]
      apply count_le
      intro g
      apply mem_of_coprime_quotient_order N
      rw [sevenOrder g, Nat.prime_seven.coprime_iff_not_dvd, ← Subgroup.index_eq_card]
      intro hd
      have hh := Nat.mul_dvd_mul h hd
      rw [N.card_mul_index, hcard] at hh
      exact (by decide : ¬ 7 * 7 ∣ 504) hh
    · simp only [ite_eq_right h]
      exact congruence 7 (by rw [hcard]; decide) h
  have c3 : if 3 ∣ Nat.card N then True else Nat.card N ≡ 1 [MOD 3] := by
    by_cases h : 3 ∣ Nat.card N
    · simp [h]
    · simpa only [ite_eq_right h] using congruence 3 (by rw [hcard]; decide) h
  have hn : Nat.card N = 1 ∨ Nat.card N = 36 ∨ Nat.card N = 252 :=
    finite_normal_arithmetic ⟨Nat.card N,hlt⟩ hdvd c7 c3
  have exclude (hn : Nat.card N = 36 ∨ Nat.card N = 252) : False := by
    have hquot : Nat.card (G ⧸ N) = 14 ∨ Nat.card (G ⧸ N) = 2 := by
      rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, hcard]
      rcases hn with h | h
      · left; rw [h]
      · right; rw [h]
    have h₃ : ∀ g : Primary G 3, (g : G) ∈ N := by
      intro g
      apply mem_of_coprime_quotient_order N
      rcases threeOrder g with h | h <;>
        rcases hquot with hq | hq <;> rw [h,hq] <;> decide
    have hlow := count_le 3 h₃
    rw [count3] at hlow
    rcases hn with h | h
    · omega
    · have h₇ : ∀ g : Primary G 7, (g : G) ∈ N := by
        intro g
        apply mem_of_coprime_quotient_order N
        rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, hcard, h]
        rw [sevenOrder g]
        decide
      let inc : Primary G 3 ⊕ Primary G 7 → N :=
        Sum.elim (fun g => ⟨g.val,h₃ g⟩) (fun g => ⟨g.val,h₇ g⟩)
      have hi : Function.Injective inc := by
        intro a b he
        have heq := congrArg (fun x : N => x.val) he
        cases a with
        | inl a =>
          cases b with
          | inl b => exact congrArg Sum.inl (Subtype.ext heq)
          | inr b =>
            have eq : (a : G) = (b : G) := heq
            have h := (congrArg orderOf eq).trans (sevenOrder b)
            rcases threeOrder a with k | k <;> rw [h] at k <;> contradiction
        | inr a =>
          cases b with
          | inl b =>
            have eq : (a : G) = (b : G) := heq
            have h := (congrArg orderOf eq.symm).trans (sevenOrder a)
            rcases threeOrder b with k | k <;> rw [h] at k <;> contradiction
          | inr b => exact congrArg Sum.inr (Subtype.ext heq)
      have hh := Nat.card_le_card_of_injective inc hi
      rw [Nat.card_sum, count3, count7, h] at hh
      omega
  exact (eq_bot_iff_card N).mpr (hn.resolve_right exclude)

#print axioms simple_order504_of_divisibility

end OrderDivisibility
