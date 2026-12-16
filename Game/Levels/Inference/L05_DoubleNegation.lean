import Game.Topics.Inference

World "Inference"
Level 5
Title "二重否定の除去と導入"

Introduction "
¬ ¬ P は (¬ P) → False です。古典論理では P と同値ですが、二方向で使う論理は異なります。順方向では背理法を、逆方向では否定の定義を使います。
"

/-- 二重否定の除去と導入。表示された命題を証明してください。 -/
Statement (P : Prop) : (¬ ¬ P) ↔ P := by
  Hint "一般の二重否定除去を扱うため  を明示します。"
  Hint (hidden := true) "一般の二重否定除去を扱うため `classical` を明示します。"
  classical
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "同値を `constructor` で二方向に分けます。"
  constructor
  Hint "順方向の仮定 ¬¬P を  で導入します。"
  Hint (hidden := true) "順方向の仮定 ¬¬P を `intro h` で導入します。"
  intro h
  Hint "結論の否定を仮定して矛盾を導く。"
  Hint (hidden := true) "P を背理法で証明します。`by_contra hp`。"
  by_contra hp
  Hint "仮定 ¬¬P に ¬P を渡せば矛盾します。。"
  Hint (hidden := true) "仮定 ¬¬P に ¬P を渡せば矛盾します。`exact {h} {hp}`。"
  exact h hp
  Hint "逆方向です。 で P と ¬P を仮定します。"
  Hint (hidden := true) "逆方向です。`intro hp hnp` で P と ¬P を仮定します。"
  intro hp hnp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "否定の定義から `exact {hnp} {hp}` で終わります。"
  exact hnp hp

Conclusion "
¬¬P → P は一般に古典論理を使います。一方、P → ¬¬P は否定の定義だけで証明できます。この差を後の公理確認でも比較します。
"
