import Game.Topics.Inference

World "Inference"
Level 17
Title "決定可能性が与えられた命題の排中律"

Introduction "
第2回第6問と同じ `P ∨ ¬ P` がゴールです。今回は `[Decidable P]` が仮定に加わりました。これは、`P` の証明を持つ場合と `¬ P` の証明を持つ場合のいずれかを、Lean が利用できるという意味です。

`by_cases hp : P` はこの判定を使います。そこで、任意の命題に対する排中律を新たに使わずに、与えられた `P` について選言を証明できます。
"

/-- 決定可能性が与えられた命題の排中律。 -/
Statement (P : Prop) [Decidable P] : P ∨ ¬ P := by
  Hint (strict := true) "P を判定できるという情報が与えられています。判定の二つの結果に分かれましょう。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint "真と判定された枝です。選言の左側を示します。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "真の枝で得た証明が P そのものです。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "偽と判定された枝では、選言の右側を示します。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "この判定結果には P が成立しないという証明が含まれています。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp

Conclusion "
### 紙の証明
与えられた判定から `P` の証明が得られる場合は選言の左側を、`¬ P` の証明が得られる場合は右側を示します。この二つの場合で尽くせる根拠は、与えられた `[Decidable P]` です。一般の排中律は要りません。

例えば、自然数の等しさは計算で判定できます。一方、古典論理を使うと、具体的な計算法が分からない命題にも形式上 `Decidable` を与えられます。そのため、判定を仮定できることだけでは、実行できる計算法があるとは限りません。

補助教材 `Test/World05Axioms.lean` の `#print axioms TextII.decidableExcludedMiddle` で、この定理の証明が公理に依存しないことを確認できます。第2回第6問に対応する `TextII.excludedMiddle` と比べてみましょう。
"
