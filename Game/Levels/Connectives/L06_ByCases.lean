import Game.Topics.Connectives

World "Connectives"
Level 6
Title "命題の真偽による場合分け"

Introduction "
`by_cases hp : P` は P が成り立つ場合と成り立たない場合に分けます。任意の命題 P についてこの場合分けを行うときは、古典論理の排中律を利用できます。今回のゴールそのものが排中律です。
"

/-- 命題の真偽による場合分け。表示された命題を証明してください。 -/
Statement (P : Prop) : P ∨ ¬ P := by
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "`by_cases hp : P` で二つの場合に分けます。"
  by_cases hp : P
  Hint "最初は {hp} : P です。 を使います。"
  Hint (hidden := true) "最初は {hp} : P です。`left` を使います。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で示します。"
  exact hp
  Hint "次は {hp} : ¬ P です。 を使います。"
  Hint (hidden := true) "次は {hp} : ¬ P です。`right` を使います。"
  right
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で示します。"
  exact hp

NewTactic by_cases

Conclusion "
これは排中律を使わずに排中律を導いた証明ではありません。任意の命題に対する `by_cases` が古典的な場合分けを提供しています。`rcases` は既に与えられた選言を分解する点が異なります。
"
