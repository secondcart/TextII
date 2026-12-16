import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 11
Title "命題11.4(2)：同値性と同値類の等号"

Introduction "順方向では a が共通の元となります。逆方向では a が自分の同値類に属することと集合の等号を使います。"

/-- 命題11.4(2)：同値性と同値類の等号。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  Hint "二方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "a と b が同値と仮定します。"
  Hint (hidden := true) "入力例：`intro hab`。変数名は画面に合わせてください。"
  intro hab
  Hint "前問の定理に帰着します。"
  Hint (hidden := true) "入力例：`apply TextII.classEqOfCommon h a b`。変数名は画面に合わせてください。"
  apply TextII.classEqOfCommon h a b
  Hint "共通の元として a を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨a, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨a, ?_, ?_⟩
  Hint "a は自身の同値類に属します。"
  Hint (hidden := true) "入力例：`exact h.refl a`。変数名は画面に合わせてください。"
  exact h.refl a
  Hint "a は b の同値類にも属します。"
  Hint (hidden := true) "入力例：`exact hab`。変数名は画面に合わせてください。"
  exact hab
  Hint "逆方向では同値類の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro heq`。変数名は画面に合わせてください。"
  intro heq
  Hint (strict := true) "a 自身の同値類への所属を得ます。"
  Hint (hidden := true) "入力例：`have ha : a ∈ TextII.eqClass R a := h.refl a`。変数名は画面に合わせてください。"
  have ha : a ∈ TextII.eqClass R a := h.refl a
  Hint "ha の集合を等号で書き換えます。"
  Hint (hidden := true) "入力例：`rw [heq] at ha`。変数名は画面に合わせてください。"
  rw [heq] at ha
  Hint "残る所属が R a b の証明です。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha

NewTheorem TextII.classEqOfCommon

Conclusion "同値類の等号を関係の証明へ帰着できるようになりました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二方向を証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 a と b が同値と仮定します。 Lean：`intro hab`\n3. 結論を導く定理の前提を新たな目標とする。 前問の定理に帰着します。 Lean：`apply TextII.classEqOfCommon h a b`\n4. 現在のゴールに対応する証明操作を行う。 共通の元として a を選びます。 Lean：`refine ⟨a, ?_, ?_⟩`\n5. 得られた証明を現在の結論に適用する。 a は自身の同値類に属します。 Lean：`exact h.refl a`\n6. 得られた証明を現在の結論に適用する。 a は b の同値類にも属します。 Lean：`exact hab`\n7. 仮定を置くか、任意の対象を固定する。 逆方向では同値類の等号を仮定します。 Lean：`intro heq`\n8. 後で利用する中間結果を証明する。 a 自身の同値類への所属を得ます。 Lean：`have ha : a ∈ TextII.eqClass R a := h.refl a`\n9. 等式または同値を用いて書き換える。 ha の集合を等号で書き換えます。 Lean：`rw [heq] at ha`\n10. 得られた証明を現在の結論に適用する。 残る所属が R a b の証明です。 Lean：`exact ha`"
