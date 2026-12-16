import Game.Topics.Connectives

World "Connectives"
Level 9
Title "真理値表をLeanで再現する"

Introduction "
第7問と同じ命題ですが、今度は別の証明方針を学びます。P,Q の真偽の組は4通りしかありません。真理値表の4行（真真、真偽、偽真、偽偽）を場合分けで再現し、各行を `simp [hp, hq]` で簡約します。
"

/-- 真理値表をLeanで再現する。表示された命題を証明してください。 -/
Statement (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "`by_cases hp : P` で P の真偽を分けます。"
  by_cases hp : P
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "P が真の場合、`by_cases hq : Q` でさらに分けます。"
  by_cases hq : Q
  Hint "真・真の行では両辺が偽です。 とします。"
  Hint (hidden := true) "真・真の行では両辺が偽です。`simp [{hp}, {hq}]` とします。"
  simp [hp, hq]
  Hint "真・偽の行では両辺が真です。 とします。"
  Hint (hidden := true) "真・偽の行では両辺が真です。`simp [{hp}, {hq}]` とします。"
  simp [hp, hq]
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "P が偽の場合にも `by_cases hq : Q` とします。"
  by_cases hq : Q
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "偽・真の行です。`simp [{hp}, {hq}]` とします。"
  simp [hp, hq]
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "偽・偽の行です。`simp [{hp}, {hq}]` とします。"
  simp [hp, hq]

NewTactic simp

Conclusion "
4行の比較で十分なのは、論理式の真理値が P と Q の真理値だけで決まるからです。`simp` が各行の簡約を担当し、人が4通りの場合分けを行いました。第7問の構造的な証明と比較してください。
"
