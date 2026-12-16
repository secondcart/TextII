import Game.Topics.Inference

World "Inference"
Level 6
Title "De Morganの法則：連言の否定と古典論理"

Introduction "
連言の否定の同値は第2ワールドで証明しました。ここでは構成的な逆方向を取り出します。どちらかの否定が成立しているなら、両方が成立することはあり得ません。
"

/-- De Morganの法則：連言の否定と古典論理。 -/
Statement (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  Hint (strict := true) "P と Q の少なくとも一方が偽なのに、両方真だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h hpq`"
  intro h hpq
  Hint (strict := true) "両方真という仮定を分けて、どちらの肯定も使えるようにします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hpq} with ⟨hp, hq⟩`"
  rcases hpq with ⟨hp, hq⟩
  Hint (strict := true) "偽なのが P か Q かは、与えられた選言を分ければ分かります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with hnp | hnq`"
  rcases h with hnp | hnq
  -- 第6手と共通のヒント（変数名はゴールに合わせて表示）
  apply hnp
  -- 第7手と共通のヒント（変数名はゴールに合わせて表示）
  exact hp
  Hint (strict := true) "この枝の否定 {hnq} がどの命題を否定しているかを確かめ、矛盾の目標に使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint (strict := true) "両方真という仮定から取り出した {hq} が、求めていた肯定の証明です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
この方向は排中律を使わずに証明できます。一般の逆向き（¬(P ∧ Q) から ¬P ∨ ¬Q）には構成的論理にない原理が必要です。第2ワールドの `TextII.deMorganAnd` と比較しましょう。
"
