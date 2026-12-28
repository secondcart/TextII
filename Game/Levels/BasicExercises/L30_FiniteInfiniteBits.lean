import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 30
Title "有限列全体と無限列全体の違い"

Introduction "
どれほど長い列も許すことと、終わりのない列を許すことには、どんな違いがあるでしょうか。`List Bool` と `TextII.BitSeq` の大きさを比べます。
"

/-- 有限列全体と無限列全体の違い。 -/
Statement : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  Hint "有限列についての主張と無限列についての主張を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "長さを限定しない有限列には、第29問の番号付けが使えます。"
  Hint (hidden := true) "入力例　`exact TextII.binaryListsCountable`"
  exact TextII.binaryListsCountable
  Hint "無限列の側では、第20回の対角線論法の結論を呼び出します。"
  Hint (hidden := true) "入力例　`exact TextII.bitSeqNotCountable`"
  exact TextII.bitSeqNotCountable

NewTheorem TextII.binaryListsCountable

Conclusion "
### 証明を振り返る
各列に終わりがあれば、長さに共通の上限がなくても自然数で番号を付けられます。一方、`TextII.BitSeq` は `ℕ → Bool` です。無限列の列挙を与えても、対角成分を反転した列が漏れるため、こちらは非可算です。
"
