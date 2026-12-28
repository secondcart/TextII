import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 22
Title "長さとビット列の組は可算"

Introduction "
長さに上限を置かなくても、有限ビット列をすべて数え上げられるでしょうか。`TextII.BinaryWords` の元 `⟨n, w⟩` は、長さ `n` とその長さの列 `w` の組です。
"

/-- 長さとビット列の組は可算。 -/
Statement : Countable TextII.BinaryWords := by
  Hint "`Σ` の添字が可算で、各長さの列も可算です。この組の型の可算性を型クラス探索で確かめましょう。"
  Hint (hidden := true) "入力例　`infer_instance`"
  infer_instance

NewDefinition TextII.BinaryWords
NewTheorem TextII.fixedLengthFinite

Conclusion "
### 紙の証明
長さは自然数で数えられます。各長さについて、第21問の有限な列全体は可算です。したがって長さ別の列を区別して集めた全体も可算です。`infer_instance` が使える二つの事実を、添字の可算性と各長さでの可算性に分けてみましょう。次からは列そのものに番号を付けます。
"
