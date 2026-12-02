package br.com.chess.game.chess;

import br.com.chess.game.boardgame.Board;
import br.com.chess.game.boardgame.Piece;
import br.com.chess.game.boardgame.Position;
import br.com.chess.game.chess.utils.Color;

public abstract class ChessPiece extends Piece {
    //@ public model non_null Color colorModel;
    //@ public model int moveCountModel;

    private /*@ non_null @*/ Color color; //@ in colorModel;
    private int moveCount; //@ in moveCountModel;

    //@ private represents colorModel = color;
    //@ private represents moveCountModel = moveCount;

    //@ public instance invariant colorModel != null;
    //@ public instance invariant moveCountModel >= 0;

    //@ public instance initially moveCountModel == 0;
    //@ public instance constraint colorModel == \old(colorModel);

    /*@ public normal_behavior
    @ requires board != null;
    @ requires color != null;
    @ ensures this.boardModel == board;
    @ ensures this.positionModel == null;
    @ ensures this.colorModel == color;
    @ ensures this.moveCountModel == 0;
    @*/
    public /*@ pure @*/ ChessPiece(Board board, Color color) {
        super(board);
        this.color = color;
    }

    /*@ public normal_behavior
    @ ensures \result == colorModel;
    @ assignable \nothing;
    @*/
    public /*@ spec_pure @*/ Color getColor() {
        return color;
    }

    /*@ public normal_behavior
    @ ensures \result == moveCountModel;
    @ assignable \nothing;
    @*/
    public /*@ pure @*/ int getMoveCount() {
        return moveCount;
    }

    /*@ public normal_behavior
    @ requires moveCountModel < Integer.MAX_VALUE;
    @ assignable moveCountModel;
    @ ensures moveCountModel == \old(moveCountModel) + 1;
    @*/
    public void increaseMoveCount() {
        moveCount++;
    }

    /*@ public normal_behavior
    @ requires moveCountModel > 0;
    @ assignable moveCountModel;
    @ ensures moveCountModel == \old(moveCountModel) - 1;
    @*/
    public void decreaseMoveCount() {
        moveCount--;
    }

    /*@ protected normal_behavior
    @ requires position != null;
    @ requires getBoard() != null;
    @ requires getBoard().positionExists(position);
    @ requires getBoard().piece(position) == null || getBoard().piece(position) instanceof ChessPiece;
    @ assignable \nothing;
    @ ensures \result <==> (getBoard().piece(position) != null && ((ChessPiece) getBoard().piece(position)).colorModel != colorModel);
    @*/
    protected /*@ pure @*/ boolean isThereOpponentPiece(Position position) {
        /*@ nullable @*/ ChessPiece p = (ChessPiece)getBoard().piece(position);
        return p != null && p.color != color;
    }

    /*@ public normal_behavior
    @ requires positionModel != null;
    @ requires 0 <= positionModel.getRow();
    @ requires positionModel.getRow() < 8;
    @ requires 0 <= positionModel.getColumn();
    @ requires positionModel.getColumn() < 8;
    @ assignable \nothing;
    @ ensures \result != null;
    @ ensures \result.getColumn() == (char) ('a' + positionModel.getColumn());
    @ ensures \result.getRow() == 8 - positionModel.getRow();
    @*/
    public /*@ spec_pure @*/ ChessPosition getChessPosition() {
        return ChessPosition.fromPosition(position);
    }
}