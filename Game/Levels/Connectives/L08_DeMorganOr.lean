import Game.Topics.Connectives

World "Connectives"
Level 8
Title "De Morganの法則：選言の否定"

Introduction "
「P または Q ではない」は「P も Q も成り立たない」と同値です。順方向ではそれぞれの否定を作ります。逆方向では選言を仮定して、その各場合で矛盾を示します。
"

/-- De Morganの法則：選言の否定。表示された命題を証明してください。 -/
Statement (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  Hint "`constructor` で同値を二方向に分けます。"
  constructor
  Hint "`intro h` で ¬ (P ∨ Q) を仮定します。"
  intro h
  Hint "`constructor` で ¬ P と ¬ Q に分けます。"
  constructor
  Hint "`intro hp` で P を仮定します。"
  intro hp
  Hint "`apply {h}` で P ∨ Q をゴールにします。"
  apply h
  Hint "`left` で P を選びます。"
  left
  Hint "`exact {hp}` で示します。"
  exact hp
  Hint "次は ¬ Q です。`intro hq` とします。"
  intro hq
  Hint "`apply {h}` で P ∨ Q をゴールにします。"
  apply h
  Hint "`right` で Q を選びます。"
  right
  Hint "`exact {hq}` で示します。"
  exact hq
  Hint "逆方向です。`intro h` で ¬ P ∧ ¬ Q を仮定します。"
  intro h
  Hint "`rcases {h} with ⟨hnp, hnq⟩` で分解します。"
  rcases h with ⟨hnp, hnq⟩
  Hint "`intro hpq` で P ∨ Q を仮定します。"
  intro hpq
  Hint "`rcases {hpq} with hp | hq` で場合分けします。"
  rcases hpq with hp | hq
  Hint "P の場合は `apply {hnp}` とします。"
  apply hnp
  Hint "`exact {hp}` で矛盾を示します。"
  exact hp
  Hint "Q の場合は `apply {hnq}` とします。"
  apply hnq
  Hint "`exact {hq}` で矛盾を示します。"
  exact hq



Conclusion "
選言の否定は連言になります。今回は `by_cases` を使わずに証明できました。与えられた選言を分解するだけでよく、古典論理の排中律は不要です。後で同じ内容の定理 `TextII.deMorganOr` を利用します。
"
