import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 19
Title "直積は一般に交換できない"

Introduction "1 だけの集合と 2 だけの集合を使います。(1,2) は一方の直積に属しますが、逆順の直積には属しません。両方の元の型は ℕ なので等号で比較できます。\n補助命題は `have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨Set.mem_singleton_iff.mpr rfl, Set.mem_singleton_iff.mpr rfl⟩` と書けます。"

/-- 直積は一般に交換できない。表示された命題を証明してください。 -/
Statement : Set.prod ({1} : Set ℕ) ({2} : Set ℕ) ≠ Set.prod ({2} : Set ℕ) ({1} : Set ℕ) := by
  Hint "二つの直積が等しいと仮定します。"
  intro h
  Hint "`have` で (1,2) が最初の直積に属することを示します。両成分の一点集合への所属を反射律で組み立てます。コードは導入の説明に従い、半角波括弧で一点集合を記述します。"
  have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨Set.mem_singleton_iff.mpr rfl, Set.mem_singleton_iff.mpr rfl⟩
  Hint "集合の等号 h を使い、hp を逆順の直積への所属に書き換えます。"
  rw [h] at hp
  Hint "仮定 hp の直積の定義を展開します。"
  change (1 : ℕ) ∈ ({2} : Set ℕ) ∧ (2 : ℕ) ∈ ({1} : Set ℕ) at hp
  Hint "第一成分が 2 の一点集合に属するなら 1 = 2 です。"
  have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1
  Hint "1 = 2 は矛盾です。"
  norm_num at hbad

Conclusion "直積は一般には交換法則を満たしません。異なる型ではそもそも直接比較できない場合もあります。"
