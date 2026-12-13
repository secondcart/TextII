import Game.Levels.Sets.L01_ListedMembership
import Game.Levels.Sets.L02_ListedNonmembership
import Game.Levels.Sets.L03_PredicateSet
import Game.Levels.Sets.L04_PredicateHypothesis
import Game.Levels.Sets.L05_OrderIrrelevant
import Game.Levels.Sets.L06_DuplicatesIrrelevant
import Game.Levels.Sets.L07_SubsetDefinition
import Game.Levels.Sets.L08_SingletonSubset
import Game.Levels.Sets.L09_SubsetTrans
import Game.Levels.Sets.L10_EqualityBothSubsets
import Game.Levels.Sets.L11_Antisymm
import Game.Levels.Sets.L12_SquareInterval
import Game.Levels.Sets.L13_EmptySubset
import Game.Levels.Sets.L14_EmptyUnique
import Game.Levels.Sets.L15_SetOfSets
import Game.Levels.Sets.L16_MixedNumber
import Game.Levels.Sets.L17_MixedSingleton
import Game.Levels.Sets.L18_MixedDouble
import Game.Levels.Sets.L19_MixedDoubleSubset
import Game.Levels.Sets.L20_ExerciseMember
import Game.Levels.Sets.L21_ExerciseSingletonNotMember
import Game.Levels.Sets.L22_ExerciseSingletonSubset
import Game.Levels.Sets.L23_ExerciseEmptySubset
import Game.Levels.Sets.L24_ExerciseEmptyNotMember

World "Sets"
Title "集合と要素"
Introduction "
### 第6回：集合と要素
ここから集合論に入ります。Set α は型 α の元を持つ集合です。所属は命題関数、包含は全称量化と含意で表現できます。

第1〜6問では列挙・条件指定・外延性、第7〜14問では包含・集合の等号・空集合、第15〜19問では集合を元とする集合と混合集合、第20〜24問では章末演習6.3を学びます。

ゲームの証明入力欄では一手ずつ進め、複数ゴールは先頭から処理しましょう。型エラーと偽の命題は異なります。数と集合を同時に扱う例は簡易的な符号 Obj を使います。
"
Conclusion "
第6回をクリアしました。所属と包含、外延性、空集合の一意性を説明できるようにしましょう。次のテーマは集合演算です（この版には未収録）。
"
