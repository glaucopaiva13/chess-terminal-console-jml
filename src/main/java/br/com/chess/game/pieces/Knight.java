package br.com.chess.game.pieces;

import br.com.chess.game.boardgame.Board;
import br.com.chess.game.boardgame.Position;
import br.com.chess.game.chess.ChessPiece;
import br.com.chess.game.chess.utils.Color;

// CONCLUÍDO

public class Knight extends ChessPiece {
    //@ private represents modelString = "C".chars;

    /*@ public normal_behavior
    @ requires board != null;
    @ requires color != null;
    @ assignable \nothing;
    @ ensures this.boardModel == board;
    @ ensures this.positionModel == null;
    @ ensures this.colorModel == color;
    @ ensures this.moveCountModel == 0;
    @*/
    public /*@ pure @*/ Knight(Board board, Color color) {
        super(board, color);
    }

    public /*@ pure @*/ String toString() {
        return "C";
    }

    /*@ private normal_behavior
    @ requires getBoard() != null;
    @ requires position != null;
    @ requires getBoard().positionExists(position);
    @ requires getBoard().piece(position) == null || getBoard().piece(position) instanceof ChessPiece;
    @ assignable \nothing;
    @ ensures \result <==> (getBoard().piece(position) == null || ((ChessPiece) getBoard().piece(position)).colorModel != colorModel);
    @*/
    private /*@ pure @*/ boolean canMove(Position position) {
        return getBoard().piece(position) == null || isThereOpponentPiece(position);
    }

    /*@ also
    @ public normal_behavior
    @ requires positionModel != null;
    @ assignable \nothing;
    @ ensures \result != null;
    @ ensures \fresh(\result);
    @ ensures \result.length == boardModel.rows;
    @*/
    @Override
    public boolean[][] possibleMoves() {
        boolean[][] mat = new boolean[getBoard().getRows()][getBoard().getColumns()];
        Position p = new Position(0, 0);

        p.setValues(position.getRow() - 1, position.getColumn() - 2);
        if (getBoard().positionExists(p) && canMove(p)) {
            mat[p.getRow()][p.getColumn()] = true;
        }

        p.setValues(position.getRow() - 2, position.getColumn() - 1);
        if (getBoard().positionExists(p) && canMove(p)) {
            mat[p.getRow()][p.getColumn()] = true;
        }

        p.setValues(position.getRow() - 2, position.getColumn() + 1);
        if (getBoard().positionExists(p) && canMove(p)) {
            mat[p.getRow()][p.getColumn()] = true;
        }

        p.setValues(position.getRow() - 1, position.getColumn() + 2);
        if (getBoard().positionExists(p) && canMove(p)) {
            mat[p.getRow()][p.getColumn()] = true;
        }

        p.setValues(position.getRow() + 1, position.getColumn() + 2);
        if (getBoard().positionExists(p) && canMove(p)) {
            mat[p.getRow()][p.getColumn()] = true;
        }

        p.setValues(position.getRow() + 2, position.getColumn() + 1);
        if (getBoard().positionExists(p) && canMove(p)) {
            mat[p.getRow()][p.getColumn()] = true;
        }

        p.setValues(position.getRow() + 2, position.getColumn() - 1);
        if (getBoard().positionExists(p) && canMove(p)) {
            mat[p.getRow()][p.getColumn()] = true;
        }

        p.setValues(position.getRow() + 1, position.getColumn() - 2);
        if (getBoard().positionExists(p) && canMove(p)) {
            mat[p.getRow()][p.getColumn()] = true;
        }

        return mat;
    }
}