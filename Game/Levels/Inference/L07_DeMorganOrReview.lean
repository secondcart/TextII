import Game.Topics.Inference

World "Inference"
Level 7
Title "De Morganの法則：選言の否定"

Introduction "
第2ワールドの法則を復習します。今回は証明済みの `TextII.deMorganOr` を呼ぶだけでなく、両方向に一般の排中律が不要なことを自分の証明で確かめましょう。
"

/-- De Morganの法則：選言の否定。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "同値を `constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "選言の否定を仮定します。`intro h`。"
  intro h
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "二つの否定を示すため `constructor` を使います。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "P を仮定します。`intro hp`。"
  intro hp
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {h}` でゴールを P ∨ Q にします。"
  apply h
  Hint "選言の左側を示す。"
  Hint (hidden := true) "`left` で P を選びます。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}`。"
  exact hp
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "次は Q を仮定します。`intro hq`。"
  intro hq
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {h}` で選言を作る方針にします。"
  apply h
  Hint "選言の右側を示す。"
  Hint (hidden := true) "`right` で Q を選びます。"
  right
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hq}`。"
  exact hq
  Hint "逆方向では二つの否定と選言を仮定します。。"
  Hint (hidden := true) "逆方向では二つの否定と選言を仮定します。`intro h hpq`。"
  intro h hpq
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "選言を分解します。`rcases {hpq} with hp | hq`。"
  rcases hpq with hp | hq
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "連言の左側は ¬P です。`exact {h}.1 {hp}`。"
  exact h.1 hp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "連言の右側は ¬Q です。`exact {h}.2 {hq}`。"
  exact h.2 hq

Conclusion "
選言を作るには片方で十分です。選言の否定からは両方の否定が従います。逆方向は既に与えられた選言を分解するだけです。`by_cases` や古典的な背理法はどちらの方向にも不要でした。
"
