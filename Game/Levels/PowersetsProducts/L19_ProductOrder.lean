import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 19
Title "直積は一般に交換できない"

Introduction "
1 だけの集合と 2 だけの集合を使います。(1,2) は一方の直積に属しますが、逆順の直積には属しません。両方の元の型は ℕ なので等号で比較できます。
"

/-- 直積は一般に交換できない。 -/
Statement : Set.prod ({1} : Set ℕ) ({2} : Set ℕ) ≠ Set.prod ({2} : Set ℕ) ({1} : Set ℕ) := by
  Hint (strict := true) "二つの直積が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "途中で使う `(1, 2) ∈ \{1}.prod \{2}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod (\{1} : Set ℕ) (\{2} : Set ℕ) := ⟨rfl, rfl⟩`"
  have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨rfl, rfl⟩
  Hint (strict := true) "集合の等号 {h} を使い、{hp} を逆順の直積への所属に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {hp}`"
  rw [h] at hp
  Hint (strict := true) "第一成分が 2 の一点集合に属するなら 1 = 2 です。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp {hp}.1`"
  have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1
  Hint (strict := true) "1 = 2 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

Conclusion "
### 証明を振り返る
左の直積の元 (1, 2) は、右の直積の第一成分が 2 でなければならないという条件を満たしません。この一組で二集合を区別できます。
"
