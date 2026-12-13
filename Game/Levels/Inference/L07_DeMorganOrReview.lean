import Game.Topics.Inference

World "Inference"
Level 7
Title "De Morganの法則：選言の否定"

Introduction "
第2ワールドの法則を復習します。今回は証明済みの `TextII.deMorganOr` を呼ぶだけでなく、両方向に一般の排中律が不要なことを自分の証明で確かめましょう。
"

/-- De Morganの法則：選言の否定。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  Hint "同値を `constructor` で二方向に分けます。"
  constructor
  Hint "選言の否定を仮定します。`intro h`。"
  intro h
  Hint "二つの否定を示すため `constructor` を使います。"
  constructor
  Hint "P を仮定します。`intro hp`。"
  intro hp
  Hint "`apply {h}` でゴールを P ∨ Q にします。"
  apply h
  Hint "`left` で P を選びます。"
  left
  Hint "`exact {hp}`。"
  exact hp
  Hint "次は Q を仮定します。`intro hq`。"
  intro hq
  Hint "`apply {h}` で選言を作る方針にします。"
  apply h
  Hint "`right` で Q を選びます。"
  right
  Hint "`exact {hq}`。"
  exact hq
  Hint "逆方向では二つの否定と選言を仮定します。`intro h hpq`。"
  intro h hpq
  Hint "選言を分解します。`rcases {hpq} with hp | hq`。"
  rcases hpq with hp | hq
  Hint "連言の左側は ¬P です。`exact {h}.1 {hp}`。"
  exact h.1 hp
  Hint "連言の右側は ¬Q です。`exact {h}.2 {hq}`。"
  exact h.2 hq

Conclusion "
選言を作るには片方で十分です。選言の否定からは両方の否定が従います。逆方向は既に与えられた選言を分解するだけです。`by_cases` や古典的な背理法はどちらの方向にも不要でした。
"
