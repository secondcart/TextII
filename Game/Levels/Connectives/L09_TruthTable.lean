import Game.Topics.Connectives

World "Connectives"
Level 9
Title "真理値表をLeanで再現する"

Introduction "
第7問と同じ命題ですが、今度は別の証明方針を学びます。P,Q の真偽の組は4通りしかありません。真理値表の4行（真真、真偽、偽真、偽偽）を場合分けで再現し、各行を `simp [hp, hq]` で簡約します。
"

/-- 真理値表をLeanで再現する。 -/
Statement (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  Hint (strict := true) "真理値表の行を作るため、まず P が真か偽かで二組に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint (strict := true) "P が真の二行を、今度は Q の真偽で分けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hq : {Q}`"
  by_cases hq : Q
  Hint (strict := true) "両方真の行です。連言の否定も、二つの否定の選言も偽になります。"
  Hint (hidden := true) (strict := true) "入力例　`simp [{hp}, {hq}]`"
  simp [hp, hq]
  Hint (strict := true) "P は真で Q は偽の行です。Q が偽なので同値の両辺は真です。"
  Hint (hidden := true) (strict := true) "入力例　`simp [{hp}, {hq}]`"
  simp [hp, hq]
  Hint (strict := true) "次は P が偽の二行です。残っている Q の真偽を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hq : {Q}`"
  by_cases hq : Q
  Hint (strict := true) "P が偽で Q が真の行では、P の否定が右辺を真にします。左辺も確認しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`simp [{hp}, {hq}]`"
  simp [hp, hq]
  Hint (strict := true) "両方偽の行では、連言は偽で二つの否定はともに真です。左右を簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [{hp}, {hq}]`"
  simp [hp, hq]

NewTactic simp

Conclusion "
### 証明を振り返る
4行の比較で十分なのは、論理式の真理値が P と Q の真理値だけで決まるからです。`simp` が各行の簡約を担当し、人が4通りの場合分けを行いました。第7問の構造的な証明と比較してください。
"
