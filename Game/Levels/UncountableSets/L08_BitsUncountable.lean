import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 8
Title "定理20.1：0–1無限列全体は非可算"

Introduction "定理20.1：0–1無限列全体は非可算。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 定理20.1：0–1無限列全体は非可算。 -/
Statement : ¬ Countable TextII.BitSeq := by
  Hint "可算であると仮定します。"
  Hint (hidden := true) "入力例：`intro hc`。変数名は画面に合わせてください。"
  intro hc
  Hint "全射による列挙を得るため、空でないという証明を型クラスとして登録します。"
  Hint (hidden := true) "入力例：`letI : Nonempty TextII.BitSeq := TextII.bitsNonempty`。変数名は画面に合わせてください。"
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  Hint "第19ワールドの非空集合の可算性と列挙の同値を使います。"
  Hint (hidden := true) "入力例：`rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩`。変数名は画面に合わせてください。"
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  Hint "どの列挙も全射になれないことに矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.noSurjBitSeq f hf`。変数名は画面に合わせてください。"
  exact TextII.noSurjBitSeq f hf

NewTheorem TextII.bitsNonempty TextII.noSurjBitSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 可算であると仮定します。 Lean：`intro hc`\n2. 現在のゴールに対応する証明操作を行う。 全射による列挙を得るため、空でないという証明を型クラスとして登録します。 Lean：`letI : Nonempty TextII.BitSeq := TextII.bitsNonempty`\n3. 仮定を分解し、必要な証人や条件を取り出す。 第19ワールドの非空集合の可算性と列挙の同値を使います。 Lean：`rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩`\n4. 得られた証明を現在の結論に適用する。 どの列挙も全射になれないことに矛盾します。 Lean：`exact TextII.noSurjBitSeq f hf`"
