import Game.Topics.Connectives

World "Connectives"
Level 4
Title "選言を場合分けする"

Introduction "
連言の仮定からは二つの証明を同時に取り出せますが、選言の仮定からは取り出せません。P の場合と Q の場合に分け、各場合で Q ∨ P を示します。
"

/-- 選言を場合分けする。表示された命題を証明してください。 -/
Statement (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  Hint "`rcases {h} with hp | hq` で場合分けします。"
  rcases h with hp | hq
  Hint "P の場合です。ゴール Q ∨ P の右側を `right` で選びます。"
  right
  Hint "`exact {hp}` で示します。"
  exact hp
  Hint "Q の場合です。左側を `left` で選びます。"
  left
  Hint "`exact {hq}` で示します。"
  exact hq



Conclusion "
`rcases h with ⟨hp, hq⟩` と `rcases h with hp | hq` の違いは、連言の分解と選言の場合分けです。後者ではどちらの場合も結論を示します。
"
