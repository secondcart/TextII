import Game.Topics.Inference

World "Inference"
Level 5
Title "二重否定の除去と導入"

Introduction "
`¬ ¬ P` は `(¬ P) → False` という意味です。二重否定を外すときには背理法を使います。逆に、`P` に二重否定を付けるときには、否定の定義だけで進められます。
"

/-- 二重否定の除去と導入。 -/
Statement (P : Prop) : (¬ ¬ P) ↔ P := by
  Hint "二重否定を外す向きと、付ける向きの違いに注意しましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "前半では「P が偽ということはない」と仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "P を背理法で示します。もし P が偽だったらどうなりますか？"
  Hint (hidden := true) "入力例　`by_contra hp`"
  by_contra hp
  Hint "最初の仮定が否定していたものこそ、いま仮定した P の否定です。"
  Hint (hidden := true) "入力例　`exact {h} {hp}`"
  exact h hp
  Hint "後半では P とその否定を順に仮定し、矛盾を目指します。"
  Hint (hidden := true) "入力例　`intro hp hnp`"
  intro hp hnp
  Hint "P の否定に P の証明を渡すだけで矛盾です。この向きに背理法は要りません。"
  Hint (hidden := true) "入力例　`exact {hnp} {hp}`"
  exact hnp hp

Conclusion "
### 証明を振り返る
順方向では `¬ ¬ P` を仮定します。もし `¬ P` なら矛盾するので、古典論理の背理法 `by_contra` により `P` が従います。ここで排中律を使っています。

逆方向では、`P` の証明を `¬ P` の証明に渡すと矛盾します。これで `¬ ¬ P` が示せるので、この向きに排中律は要りません。
"
