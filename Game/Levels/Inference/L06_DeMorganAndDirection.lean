import Game.Topics.Inference

World "Inference"
Level 6
Title "De Morganの法則：連言の否定と古典論理"

Introduction "
連言の否定の同値は第2ワールドで証明しました。ここでは構成的な逆方向を取り出します。どちらかの否定が成立しているなら、両方が成立することはあり得ません。
"

/-- De Morganの法則：連言の否定と古典論理。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  Hint "選言と連言を仮定します。`intro h hpq`。"
  intro h hpq
  Hint "連言から P と Q の証明を取り出します。`rcases {hpq} with ⟨hp, hq⟩`。"
  rcases hpq with ⟨hp, hq⟩
  Hint "選言を `rcases {h} with hnp | hnq` で場合分けします。"
  rcases h with hnp | hnq
  Hint "P と ¬P が矛盾します。`exact {hnp} {hp}`。"
  exact hnp hp
  Hint "Q と ¬Q が矛盾します。`exact {hnq} {hq}`。"
  exact hnq hq

Conclusion "
この方向は排中律を使わずに証明できます。一般の逆向き（¬(P ∧ Q) から ¬P ∨ ¬Q）には構成的論理にない原理が必要です。第2ワールドの `TextII.deMorganAnd` と比較しましょう。
"
