import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 28
Title "正則性で二つの対象の所属循環を否定する"

Introduction "
第27問で使った一点集合を対に替えます。`x ∈ y` と `y ∈ x` が同時に成り立つとき、正則性が要求する元をこの対から取れるでしょうか。
"

/-- 正則性で二つの対象の所属循環を否定する。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  Hint "二つの所属がともに成立すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "連言を分解して、所属の向きごとに名前を付けましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hxy, hyx⟩`"
  rcases h with ⟨hxy, hyx⟩
  Hint (strict := true) "対の公理を使い、二つの対象を一つの集合に集めます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPair} {x} {y} with ⟨C, hC⟩`"
  rcases hPair x y with ⟨C, hC⟩
  Hint (strict := true) "左の候補が `{C}` に入ることを、対の条件から示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hxC : {E} {x} {C} := ({hC} {x}).mpr (Or.inl rfl)`"
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  Hint (strict := true) "右の候補についても、後で使う所属を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hyC : {E} {y} {C} := ({hC} {y}).mpr (Or.inr rfl)`"
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  Hint "`{C}` の非空性には今の所属の一つで十分です。正則性で元を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hFound} {C} ⟨{x}, {hxC}⟩ with ⟨z, hzC, hz⟩`"
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  Hint (strict := true) "`{z}` が対のどちらの候補か、所属条件で場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hC} {z}).mp {hzC} with hzx | hzy`"
  rcases (hC z).mp hzC with hzx | hzy
  Hint "最初の枝の等式で、共通の元を禁じる条件 `{hz}` を書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hzx}] at {hz}`"
  rw [hzx] at hz
  Hint "`{x}` と `{C}` にともに属するのはどの対象ですか。"
  Hint (hidden := true) "入力例　`exact {hz} {y} {hyx} {hyC}`"
  exact hz y hyx hyC
  Hint "次の枝の等式を使い、`{hz}` を今度の候補についての条件に直します。"
  Hint (hidden := true) "入力例　`rw [{hzy}] at {hz}`"
  rw [hzy] at hz
  Hint "今度は `{y}` と `{C}` の共通の元を `{hz}` に渡します。"
  Hint (hidden := true) "入力例　`exact {hz} {x} {hxy} {hxC}`"
  exact hz x hxy hxC

NewTheorem TextII.noTwoCycle
DisabledTheorem TextII.noTwoCycle

Conclusion "
### 紙の証明
`x ∈ y` と `y ∈ x` を仮定し、対の公理で `C = {x, y}` を作ります。正則性によれば、`C` と共通の元を持たない `z ∈ C` があります。`z = x` なら `y` が、`z = y` なら `x` が共通の元です。どちらでも矛盾するので、二つの所属は両立しません。`x ≠ y` は必要ありません。
"
