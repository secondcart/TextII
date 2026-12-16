import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 4
Title "演習28.2(3)：有理数解の不存在の二つの表現"

Introduction "ここで証明するのは二つの翻訳の論理的同値性であり、平方根2の無理性そのものではありません。"

/-- 演習28.2(3)：有理数解の不存在の二つの表現。 -/
Statement : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  Hint "同値の二方向を示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "解が存在しないと仮定して、任意の解候補を取ります。"
  Hint (hidden := true) "入力例：`intro h x hx`。変数名は画面に合わせてください。"
  intro h x hx
  Hint "存在命題の証人を組み立てると矛盾します。"
  Hint (hidden := true) "入力例：`exact h ⟨x, hx⟩`。変数名は画面に合わせてください。"
  exact h ⟨x, hx⟩
  Hint "どの有理数も解でないと仮定します。"
  Hint (hidden := true) "入力例：`intro h he`。変数名は画面に合わせてください。"
  intro h he
  Hint "存在命題から証人を取り出します。"
  Hint (hidden := true) "入力例：`rcases he with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases he with ⟨x, hx⟩
  Hint "その証人について全称命題を適用します。"
  Hint (hidden := true) "入力例：`exact h x hx`。変数名は画面に合わせてください。"
  exact h x hx

NewTheorem TextII.reviewSmallerPositive

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値の二方向を示します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 解が存在しないと仮定して、任意の解候補を取ります。 Lean：`intro h x hx`\n3. 得られた証明を現在の結論に適用する。 存在命題の証人を組み立てると矛盾します。 Lean：`exact h ⟨x, hx⟩`\n4. 仮定を置くか、任意の対象を固定する。 どの有理数も解でないと仮定します。 Lean：`intro h he`\n5. 仮定を分解し、必要な証人や条件を取り出す。 存在命題から証人を取り出します。 Lean：`rcases he with ⟨x, hx⟩`\n6. 得られた証明を現在の結論に適用する。 その証人について全称命題を適用します。 Lean：`exact h x hx`"
