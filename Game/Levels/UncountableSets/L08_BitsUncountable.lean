import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 8
Title "定理20.1：0–1無限列全体は非可算"

Introduction "定理20.1：0–1無限列全体は非可算。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 定理20.1：0–1無限列全体は非可算。 -/
Statement : ¬ Countable TextII.BitSeq := by
  Hint "可算であると仮定します。"
  intro hc
  Hint "全射による列挙を得るため、空でないという証明を型クラスとして登録します。"
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  Hint "第19ワールドの非空集合の可算性と列挙の同値を使います。"
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  Hint "どの列挙も全射になれないことに矛盾します。"
  exact TextII.noSurjBitSeq f hf

NewTheorem TextII.bitsNonempty TextII.noSurjBitSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
