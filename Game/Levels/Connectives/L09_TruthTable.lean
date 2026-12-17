import Game.Topics.Connectives

World "Connectives"
Level 9
Title "真理値表をLeanで再現する"

Introduction "
第7問の連言の否定を、今度は真理値表で確かめます。古典論理では `P` も `Q` もそれぞれ真か偽のどちらかです。そこで `by_cases` を使って、真真・真偽・偽真・偽偽の4通りを調べます。

`simp [hp, hq]` は、その行で得た仮定 `hp` と `hq` を使って式を簡約します。入力の前に、同値の両辺がその行で真になるか偽になるかを予想してみましょう。
"

/-- 真理値表をLeanで再現する。 -/
Statement (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  Hint (strict := true) "真理値表の行を作るため、まず P が真か偽かで二組に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint (strict := true) "P が真の二行を、今度は Q の真偽で分けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hq : {Q}`"
  by_cases hq : Q
  Hint "両方真の行です。連言の否定も、二つの否定の選言も偽になります。"
  Hint (hidden := true) "入力例　`simp [{hp}, {hq}]`"
  simp [hp, hq]
  Hint "P は真で Q は偽の行です。Q が偽なので同値の両辺は真です。"
  Hint (hidden := true) "入力例　`simp [{hp}, {hq}]`"
  simp [hp, hq]
  Hint (strict := true) "次は P が偽の二行です。残っている Q の真偽を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hq : {Q}`"
  by_cases hq : Q
  Hint "P が偽で Q が真の行では、P の否定が右辺を真にします。左辺も確認しましょう。"
  Hint (hidden := true) "入力例　`simp [{hp}, {hq}]`"
  simp [hp, hq]
  Hint "両方偽の行では、連言は偽で二つの否定はともに真です。左右を簡約します。"
  Hint (hidden := true) "入力例　`simp [{hp}, {hq}]`"
  simp [hp, hq]

NewTactic simp

Conclusion "
### 証明を振り返る
両辺が偽になるのは `P` と `Q` がともに真の行だけです。残りの3行では、少なくとも一方が偽なので、両辺とも真です。

第7問の順方向では `P` だけで場合を分けました。今回は `P` と `Q` のそれぞれに排中律を使い、すべての場合を4行に分けました。各行に入ってから、`simp [hp, hq]` で仮定を使って式を簡約しました。
"
