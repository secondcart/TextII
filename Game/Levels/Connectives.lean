import Game.Levels.Connectives.L01_NotDefinition
import Game.Levels.Connectives.L02_Inside
import Game.Levels.Connectives.L03_AndToOr
import Game.Levels.Connectives.L04_OrCases
import Game.Levels.Connectives.L05_InclusiveOr
import Game.Levels.Connectives.L06_ByCases
import Game.Levels.Connectives.L07_DeMorganAnd
import Game.Levels.Connectives.L08_DeMorganOr
import Game.Levels.Connectives.L09_TruthTable
import Game.Levels.Connectives.L10_OutsideInterval
import Game.Levels.Connectives.L11_TwoDifferentNegations
import Game.Levels.Connectives.L12_ExerciseAnd
import Game.Levels.Connectives.L13_ExerciseOr
import Game.Levels.Connectives.L14_ExerciseNotOr
import Game.Levels.Connectives.L15_ExerciseNotAnd
import Game.Levels.Connectives.L16_Distributivity

World "Connectives"
Title "否定・連言・選言"
Introduction "
### 第2回：否定・連言・選言
第1回で学んだ命題と命題関数を使い、論理記号の意味を学びます。

- 第1〜5問：否定の定義、連言・選言の構成と分解、数学の「または」
- 第6〜9問：場合分け、De Morgan の法則、真理値表
- 第10〜11問：不等式への応用、誤った否定の反例
- 第12〜16問：章末演習と分配法則

`¬ P` は `P → False` です。`P ∧ Q` は両方が真、`P ∨ Q` は少なくとも一方が真であることを表します。否定を括弧の内側に移す場合は ∧ と ∨ を交換します。

Typewriter では `·` や `case` を使わず、先頭のゴールから順番に一手ずつ証明します。ヒントの変数名は実際の画面に合わせてください。紙の真理値表や日本語の読み方は、Leanによるクリア判定とは別に確認します。
"
Conclusion "
第2回をクリアしました。両方がそろわないことと両方とも成り立たないことを区別し、De Morgan の二法則を説明できるか確認しましょう。次のテーマは含意と同値です（この版には未収録）。
"
