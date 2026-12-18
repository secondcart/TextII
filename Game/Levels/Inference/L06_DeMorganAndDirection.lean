import Game.Topics.Inference

World "Inference"
Level 6
Title "連言の否定：構成的な方向"

Introduction "
第2回第7問の De Morgan の法則から、`¬ P ∨ ¬ Q` を使って `¬ (P ∧ Q)` を示す向きを取り出します。第4問と同じく、場合分けの根拠は仮定の中にあります。
"

/-- 連言の否定：構成的な方向。 -/
Statement (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  Hint "P と Q の少なくとも一方が偽なのに、両方真だと仮定します。"
  Hint (hidden := true) "入力例　`intro h hpq`"
  intro h hpq
  Hint "両方真という仮定を分けて、どちらの肯定も使えるようにします。"
  Hint (hidden := true) "入力例　`rcases {hpq} with ⟨hp, hq⟩`"
  rcases hpq with ⟨hp, hq⟩
  Hint "偽なのが P か Q かは、与えられた選言を分ければ分かります。"
  Hint (hidden := true) "入力例　`rcases {h} with hnp | hnq`"
  rcases h with hnp | hnq
  -- 第6手と共通のヒント（変数名はゴールに合わせて表示）
  apply hnp
  -- 第7手と共通のヒント（変数名はゴールに合わせて表示）
  exact hp
  Hint "この枝の否定 {hnq} がどの命題を否定しているかを確かめ、矛盾の目標に使います。"
  Hint (hidden := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint "両方真という仮定から取り出した {hq} が、求めていた肯定の証明です。"
  Hint (hidden := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
`P ∧ Q` からは `P` と `Q` の両方を取り出せます。与えられた選言の左の場合は `P` と `¬ P` が、右の場合は `Q` と `¬ Q` が矛盾します。この向きには排中律は要りません。

第2回第7問の `TextII.deMorganAnd` では、逆に `¬ (P ∧ Q)` から `¬ P ∨ ¬ Q` を示すときに排中律を使いました。
"
