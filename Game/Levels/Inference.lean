import Game.Levels.Inference.L01_ExcludedMiddle
import Game.Levels.Inference.L02_BoolImplication
import Game.Levels.Inference.L03_NotTautology
import Game.Levels.Inference.L04_ImplicationConstructive
import Game.Levels.Inference.L05_DoubleNegation
import Game.Levels.Inference.L06_DeMorganAndDirection
import Game.Levels.Inference.L07_DeMorganOrReview
import Game.Levels.Inference.L08_IffAndReview
import Game.Levels.Inference.L09_ModusPonens
import Game.Levels.Inference.L10_ForwardReasoning
import Game.Levels.Inference.L11_KeepHypothesis
import Game.Levels.Inference.L12_PonensTautology
import Game.Levels.Inference.L13_ModusTollens
import Game.Levels.Inference.L14_AffirmingConsequent
import Game.Levels.Inference.L15_ConstructiveWitness
import Game.Levels.Inference.L16_ClassicalWitness
import Game.Levels.Inference.L17_DecidableExcludedMiddle
import Game.Levels.Inference.L18_TruthTableEquivalence
import Game.Levels.Inference.L19_PropEquivalenceReview
import Game.Levels.Inference.L20_PonensExercise
import Game.Levels.Inference.L21_DenyingAntecedent

World "Inference"
Title "恒真式と推論"
Introduction "
### 第5回：恒真式と推論
どの真理値の組合せでも真になる論理式と、そうでない論理式を区別し、証明を支える推論規則を学びます。

- 第1〜3問：恒真式、排中律、Bool の真理値表
- 第4〜8問：代表的な論理同値と古典論理の復習
- 第9〜14問：前件肯定・後件否定、前向き推論と後ろ向き推論、誤った推論
- 第15〜17問：存在証明と決定可能性
- 第18〜21問：章末演習5.2（真理値表、前件肯定、前件否定の反例）

`apply` はゴールから前提へ戻り、`apply ... at` は仮定から新しい事実を導きます。第9・10・20問は同じ命題を異なる書き方で証明し、違いを理解するための意図的な反復です。第4・6問では一般の古典論理を必要としない方向を取り出します。証明は先頭のゴールから一手ずつ処理してください。
"
Conclusion "
第5回をクリアしました。論理式が真であることと、推論規則によって証明を構成できることの違いを説明できるようにしましょう。次のテーマは集合と要素です（この版には未収録）。
"
