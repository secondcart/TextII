import Game.Topics.Inference

World "Inference"
Level 16
Title "場合分けによる存在証明の論理構造"

Introduction "
正の無理数 a と無理数 b で a^b が有理数になる組があるという例では、t=(√2)^√2 が有理数か否かで候補を変えます。この問題はその論理構造だけを抽象化しています。P が真なら u、偽なら v が条件 R を満たします。実数乗の定理そのものはここでは形式化しません。
"

/-- 場合分けによる存在証明の論理構造。表示された命題を証明してください。 -/
Statement {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  Hint "古典論理の決定可能性を利用できるようにする。"
  Hint (hidden := true) "古典論理を明示します。`classical`。"
  classical
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "`by_cases hp : P` で場合分けします。"
  by_cases hp : P
  Hint "P が成立する場合、u とその性質の証明を与えます。。"
  Hint (hidden := true) "P が成立する場合、u とその性質の証明を与えます。`exact ⟨{u}, {hu} {hp}⟩`。"
  exact ⟨u, hu hp⟩
  Hint "P が成立しない場合は v を選びます。。"
  Hint (hidden := true) "P が成立しない場合は v を選びます。`exact ⟨{v}, {hv} {hp}⟩`。"
  exact ⟨v, hv hp⟩

Conclusion "
P の真偽を実際に計算できなくても、古典論理で二つの場合を尽くせば存在を証明できます。この証明は具体的な一方の候補を計算で選んだことを意味しません。
"
