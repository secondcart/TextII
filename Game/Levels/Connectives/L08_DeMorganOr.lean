import Game.Topics.Connectives

World "Connectives"
Level 8
Title "De Morganの法則：選言の否定"

Introduction "
「P または Q ではない」は「P も Q も成り立たない」と同値です。順方向ではそれぞれの否定を作ります。逆方向では選言を仮定して、その各場合で矛盾を示します。
"

/-- De Morganの法則：選言の否定。表示された命題を証明してください。 -/
Statement (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値を二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で ¬ (P ∨ Q) を仮定します。"
  intro h
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で ¬ P と ¬ Q に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hp` で P を仮定します。"
  intro hp
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {h}` で P ∨ Q をゴールにします。"
  apply h
  Hint "選言の左側を示す。"
  Hint (hidden := true) "`left` で P を選びます。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で示します。"
  exact hp
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "次は ¬ Q です。`intro hq` とします。"
  intro hq
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {h}` で P ∨ Q をゴールにします。"
  apply h
  Hint "選言の右側を示す。"
  Hint (hidden := true) "`right` で Q を選びます。"
  right
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hq}` で示します。"
  exact hq
  Hint "逆方向です。 で ¬ P ∧ ¬ Q を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h` で ¬ P ∧ ¬ Q を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hnp, hnq⟩` で分解します。"
  rcases h with ⟨hnp, hnq⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hpq` で P ∨ Q を仮定します。"
  intro hpq
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hpq} with hp | hq` で場合分けします。"
  rcases hpq with hp | hq
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "P の場合は `apply {hnp}` とします。"
  apply hnp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で矛盾を示します。"
  exact hp
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "Q の場合は `apply {hnq}` とします。"
  apply hnq
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hq}` で矛盾を示します。"
  exact hq



Conclusion "
選言の否定は連言になります。今回は `by_cases` を使わずに証明できました。与えられた選言を分解するだけでよく、古典論理の排中律は不要です。後で同じ内容の定理 `TextII.deMorganOr` を利用します。
"
